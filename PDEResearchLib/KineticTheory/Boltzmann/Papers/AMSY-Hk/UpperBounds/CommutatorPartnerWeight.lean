import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.SingularChange
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments
import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Involution
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import PDEResearchLib.Toolkit.MeasureTheory.LpInterpolation

/-! # The leading outgoing partner-weight term in AMSY (3.3) -/

open MeasureTheory Set Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `Vel 3`. -/
local notation "S" => sphere (0 : Vel 3) 1
/-- Local notation for `V × (V × S)`. -/
local notation "X" => V × (V × S)

/-- The sine of half the scattering angle expressed in terms of its cosine `t`. -/
private def sinHalf (t : ℝ) : ℝ := Real.sqrt ((1 - t) / 2)

/-- `sinHalf` is continuous. -/
private theorem continuous_sinHalf : Continuous sinHalf := by unfold sinHalf; fun_prop

/-- If `0 ≤ γ`, then `‖v - w‖ ^ γ` is bounded above by `bracket v ^ γ * bracket w ^ γ`. -/
private theorem norm_sub_rpow_le_bracket_mul {γ : ℝ} (hγ : 0 ≤ γ) (v w : V) :
    ‖v - w‖ ^ γ ≤ bracket v ^ γ * bracket w ^ γ := by
  rw [← Real.mul_rpow (bracket_pos v).le (bracket_pos w).le]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_bracket_mul v w) hγ

/-- The spherical angular mass expressed as $2π$ times the integral over the scattering cosine. -/
private def angularMass (b : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Ioo (-1 : ℝ) 1, b t

/-- If `v ≠ w` and `m` is measurable, then `(∫⁻ σ : S, m (⟪v - w, (σ : V)⟫ / ‖v - w‖)
∂sphereMeasure 3)` equals `angularMass m`. -/
private theorem lintegral_angular_eq_mass {v w : V} (h : v ≠ w)
    {m : ℝ → ℝ≥0∞} (hm : Measurable m) :
    (∫⁻ σ : S, m (⟪v - w, (σ : V)⟫ / ‖v - w‖) ∂sphereMeasure 3) = angularMass m := by
  let e := ‖v - w‖⁻¹ • (v - w)
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr h)
  simp only [inner_div_norm_eq_inner_inv_smul, angularMass, sphereMeasure]
  exact lintegral_toSphere_comp_inner_eq_lintegral_Ioo (by simp [Vel]) he hm

/-- The velocity integral of `f` against the polynomial bracket weight of order `γ`. -/
private def weightedMass (γ : ℝ) (f : V → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * f v

set_option maxHeartbeats 900000 in
/-- Cauchy–Schwarz with the singular change of variables cancels the extra
angular factor in the outgoing square exactly. This preserves the same angular
moment for both factors. -/
private theorem lintegral_partnerWeight_le {m : ℝ → ℝ≥0∞} (hm : Measurable m)
    {γ : ℝ} (hγ : 0 ≤ γ) {f g h : V → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ) * m t * g v *
          (f w * (ENNReal.ofReal ((sinHalf t) ^ ((3 + γ) / 2)) * h (postVel v w σ)))
          ∂sphereMeasure 3) ≤
      angularMass m * weightedMass γ g * (weightedMass γ (fun w => f w ^ 2)) ^ (1 / 2 : ℝ) *
        (weightedMass γ (fun w => h w ^ 2)) ^ (1 / 2 : ℝ) := by
  let P (x : X) := x.1 - x.2.1
  let A (x : X) := ⟪P x, (x.2.2 : V)⟫ / ‖P x‖
  let r (x : X) := ENNReal.ofReal (‖P x‖ ^ γ)
  let W (x : X) := r x * m (A x) * g x.1
  let p := (3 + γ) / 2
  let f₁ (x : X) := f x.2.1
  let h₁ (x : X) := ENNReal.ofReal ((sinHalf (A x)) ^ p) * h (postVel x.1 x.2.1 x.2.2)
  let μ : Measure X := volume.prod (volume.prod (sphereMeasure 3))
  let ν := μ.withDensity W
  let D := angularMass m * weightedMass γ g
  have hP : Measurable P := by unfold P; fun_prop
  have hA : Measurable A := by unfold A; fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  have hW : Measurable W := (hr.mul (hm.comp hA)).mul (hg.comp measurable_fst)
  have hf₁ : Measurable f₁ := hf.comp (measurable_fst.comp measurable_snd)
  let H (x : X) := h (postVel x.1 x.2.1 x.2.2)
  have hH : Measurable H := hh.comp (by fun_prop)
  have hh₁ : Measurable h₁ :=
    (((continuous_sinHalf.measurable.comp hA).pow_const p).ennreal_ofReal).mul hH
  have hmeasure {F : X → ℝ≥0∞} (hF : Measurable F) :
      (∫⁻ x, F x ∂ν) = ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, W (v, w, σ) * F (v, w, σ)
        ∂sphereMeasure 3 := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hW hF, lintegral_prod _ (hW.mul hF).aemeasurable]
    refine lintegral_congr fun v => ?_
    exact lintegral_prod _ ((hW.mul hF).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hleft : (∫⁻ x, f₁ x ^ 2 ∂ν) ≤ D * weightedMass γ (fun w => f w ^ 2) := by
    rw [hmeasure (hf₁.pow_const 2)]
    let U (w : V) := ENNReal.ofReal (bracket w ^ γ) * f w ^ 2
    let B (v : V) := ENNReal.ofReal (bracket v ^ γ) * g v
    calc
      _ ≤ ∫⁻ v : V, ∫⁻ w : V, B v * (U w * angularMass m) := ?_
      _ = _ := ?_
    · apply lintegral_mono
      intro v
      refine lintegral_mono_ae ?_
      filter_upwards [Measure.ae_ne volume v] with w hw
      let t (σ : S) := ⟪v - w, (σ : V)⟫ / ‖v - w‖
      have ht : Measurable (fun σ => m (t σ)) := hm.comp (by unfold t; fun_prop)
      change (∫⁻ σ : S, ENNReal.ofReal (‖v - w‖ ^ γ) * m (t σ) * g v * f w ^ 2
        ∂sphereMeasure 3) ≤ ENNReal.ofReal (bracket v ^ γ) * g v *
          ((ENNReal.ofReal (bracket w ^ γ) * f w ^ 2) * angularMass m)
      have hc (σ : S) : ENNReal.ofReal (‖v - w‖ ^ γ) * m (t σ) * g v * f w ^ 2 =
          (ENNReal.ofReal (‖v - w‖ ^ γ) * g v * f w ^ 2) * m (t σ) := by ac_rfl
      simp_rw [hc]
      rw [lintegral_const_mul _ ht, lintegral_angular_eq_mass (Ne.symm hw) hm]
      refine (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (norm_sub_rpow_le_bracket_mul hγ v w)) (g v)) (f w ^ 2)) (angularMass m)).trans ?_
      rw [ENNReal.ofReal_mul (bracket_rpow_nonneg v _)]
      exact le_of_eq (by ac_rfl)
    · have hU : Measurable U :=
        (continuous_bracket_rpow γ).measurable.ennreal_ofReal.mul (hf.pow_const 2)
      have hB : Measurable B := (continuous_bracket_rpow γ).measurable.ennreal_ofReal.mul hg
      have he (v : V) : (∫⁻ w : V, B v * (U w * angularMass m)) =
          B v * ((∫⁻ w : V, U w) * angularMass m) := by
        rw [lintegral_const_mul _ (hU.mul_const _), lintegral_mul_const _ hU]
      simp_rw [he]
      rw [lintegral_mul_const _ hB]
      change (∫⁻ v : V, B v) * ((∫⁻ w : V, U w) * angularMass m) =
        angularMass m * (∫⁻ v : V, B v) * (∫⁻ w : V, U w)
      exact ((mul_rotate (angularMass m) (∫⁻ v : V, B v) (∫⁻ w : V, U w)).trans
        (mul_assoc _ _ _)).symm
  have hright : (∫⁻ x, h₁ x ^ 2 ∂ν) ≤ D * weightedMass γ (fun w => h w ^ 2) := by
    let m' (t : ℝ) := ENNReal.ofReal ((sinHalf t) ^ (3 + γ)) * m t
    have hm' : Measurable m' :=
      ((continuous_sinHalf.measurable.pow_const _).ennreal_ofReal).mul hm
    have hm'₀ : m' 1 = 0 := by
      simp [m', sinHalf, Real.zero_rpow (by linarith : 3 + γ ≠ 0)]
    have hm'cancel :
        (∫⁻ t in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) * m' t) =
          ∫⁻ t in Ioo (-1 : ℝ) 1, m t := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hs : 0 < sinHalf t := Real.sqrt_pos.mpr (by linarith [ht.2])
      change ENNReal.ofReal (sinHalf t ^ (-γ - 3)) *
        (ENNReal.ofReal (sinHalf t ^ (3 + γ)) * m t) = _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
        show -γ - 3 + (3 + γ) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have hc (x : X) :
        W x * h₁ x ^ 2 = g x.1 *
          (r x * m' (A x) * h (postVel x.1 x.2.1 x.2.2) ^ 2) := by
      have hs : 0 ≤ sinHalf (A x) := Real.sqrt_nonneg _
      have he : ENNReal.ofReal ((sinHalf (A x)) ^ p) ^ (2 : ℕ) =
          ENNReal.ofReal ((sinHalf (A x)) ^ (3 + γ)) := by
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs _),
          ← Real.rpow_natCast ((sinHalf (A x)) ^ p) 2, ← Real.rpow_mul hs]
        congr 2
        dsimp [p]
        ring
      unfold W h₁ m'
      rw [mul_pow, he]
      ac_rfl
    rw [hmeasure (hh₁.pow_const 2)]
    simp_rw [hc]
    have hr' (v : V) :
        (∫⁻ w : V, ∫⁻ σ : S, g v *
          (r (v, w, σ) * m' (A (v, w, σ)) * h (postVel v w σ) ^ 2) ∂sphereMeasure 3) =
          g v * (angularMass m * ∫⁻ w : V, ENNReal.ofReal (‖v - w‖ ^ γ) * h w ^ 2) := by
      let U (x : X) := r x * m' (A x) * H x ^ 2
      have hU : Measurable U := (hr.mul (hm'.comp hA)).mul (hH.pow_const 2)
      let Uv (y : V × S) := U (v, y)
      have hUv : Measurable Uv := hU.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ w : V, ∫⁻ σ : S, g v * Uv (w, σ) ∂sphereMeasure 3) = _
      have h₀ (w : V) : (∫⁻ σ : S, g v * Uv (w, σ) ∂sphereMeasure 3) =
          g v * ∫⁻ σ : S, Uv (w, σ) ∂sphereMeasure 3 :=
        lintegral_const_mul _ (hUv.comp (measurable_const.prodMk measurable_id))
      simp_rw [h₀]
      rw [lintegral_const_mul _ hUv.lintegral_prod_right']
      have he := lintegral_lintegral_power_mul_comp_postVel_partner v hm' hm'₀ γ
        (hh.pow_const 2)
      rw [hm'cancel] at he
      exact congrArg (fun t => g v * t) he
    simp_rw [hr']
    calc
      _ ≤ ∫⁻ v : V, g v * (angularMass m *
            (ENNReal.ofReal (bracket v ^ γ) * weightedMass γ (fun w => h w ^ 2))) := ?_
      _ = _ := ?_
    · apply lintegral_mono
      intro v
      apply mul_le_mul_right
      apply mul_le_mul_right
      have he (w : V) : ENNReal.ofReal (‖v - w‖ ^ γ) * h w ^ 2 ≤
          ENNReal.ofReal (bracket v ^ γ) * (ENNReal.ofReal (bracket w ^ γ) * h w ^ 2) := by
        refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (norm_sub_rpow_le_bracket_mul hγ v w)) _).trans_eq ?_
        rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), mul_assoc]
      refine (lintegral_mono he).trans_eq ?_
      exact lintegral_const_mul _ ((continuous_bracket_rpow γ).measurable.ennreal_ofReal.mul
        (hh.pow_const 2))
    · unfold D weightedMass
      have he (v : V) : g v * (angularMass m *
          (ENNReal.ofReal (bracket v ^ γ) * ∫⁻ w, ENNReal.ofReal (bracket w ^ γ) * h w ^ 2)) =
          (angularMass m * (ENNReal.ofReal (bracket v ^ γ) * g v)) *
            ∫⁻ w, ENNReal.ofReal (bracket w ^ γ) * h w ^ 2 := by ac_rfl
      simp_rw [he]
      have hB : Measurable (fun v : V => ENNReal.ofReal (bracket v ^ γ) * g v) :=
        (continuous_bracket_rpow γ).measurable.ennreal_ofReal.mul hg
      rw [lintegral_mul_const _ (hB.const_mul (angularMass m)), lintegral_const_mul _ hB]
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    hf₁.aemeasurable hh₁.aemeasurable
  simp only [ENNReal.rpow_two, Pi.mul_apply] at hCS
  rw [hmeasure (show Measurable (fun x => f₁ x * h₁ x) from hf₁.mul hh₁)] at hCS
  refine hCS.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hleft (by norm_num))
    (ENNReal.rpow_le_rpow hright (by norm_num))).trans_eq ?_)
  let L := weightedMass γ (fun w => f w ^ 2)
  let R := weightedMass γ (fun w => h w ^ 2)
  change (D * L) ^ (1 / 2 : ℝ) * (D * R) ^ (1 / 2 : ℝ) =
    D * L ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ)
  have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [ENNReal.mul_rpow_of_nonneg D L hpos, ENNReal.mul_rpow_of_nonneg D R hpos,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hpos hpos]
  norm_num [mul_assoc]

/-- The contribution of the pure partner weight in AMSY Proposition 3.1.
Here the input called `f` already includes its polynomial velocity weight.
The angular constant is the original moment at exponent
(k-(3+\gamma)/2), without a constant growing with the polynomial weight. -/
theorem lintegral_commutator_partner_weight_le {b : ℝ → ℝ≥0∞}
    (hb : Measurable b) (hb₀ : b 1 = 0) {γ k : ℝ} (hγ : 0 ≤ γ)
    {f g h : V → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ) * b t * ENNReal.ofReal ((sinHalf t) ^ k) *
          g v * f w * h (postVel v w σ) ∂sphereMeasure 3) ≤
      angularMass (fun t => b t * ENNReal.ofReal ((sinHalf t) ^ (k - (3 + γ) / 2))) *
        weightedMass γ g * (weightedMass γ (fun w => f w ^ 2)) ^ (1 / 2 : ℝ) *
        (weightedMass γ (fun w => h w ^ 2)) ^ (1 / 2 : ℝ) := by
  let m (t : ℝ) := b t * ENNReal.ofReal ((sinHalf t) ^ (k - (3 + γ) / 2))
  have hm : Measurable m :=
    hb.mul (continuous_sinHalf.measurable.pow_const _).ennreal_ofReal
  refine (le_of_eq ?_).trans (lintegral_partnerWeight_le hm hγ hf hg hh)
  refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
  let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
  dsimp only
  by_cases ht : t = 1
  · change _ * b t * _ * _ * _ * _ = _ * m t * _ * _
    simp [ht, m, hb₀]
  · have ht₁ : t < 1 := lt_of_le_of_ne
      (abs_le.mp (abs_inner_div_norm_le_one (v - w) (norm_eq_of_mem_sphere σ))).2 ht
    have hs : 0 < sinHalf t := Real.sqrt_pos.mpr (by linarith)
    have he : ENNReal.ofReal (sinHalf t ^ k) =
        ENNReal.ofReal (sinHalf t ^ (k - (3 + γ) / 2)) *
          ENNReal.ofReal (sinHalf t ^ ((3 + γ) / 2)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs, sub_add_cancel]
    change _ * b t * ENNReal.ofReal (sinHalf t ^ k) * _ * _ * _ =
      _ * m t * g v * (f w * (ENNReal.ofReal (sinHalf t ^ ((3 + γ) / 2)) * h _))
    rw [he]
    unfold m
    ac_rfl

/-- The regular Cauchy–Schwarz estimate at fixed partner velocity for AMSY
(3.5)–(3.8). The angular moment of the outgoing square includes the exact
regular Jacobian factor. -/
theorem lintegral_incoming_mul_outgoing_le
    (w : V) {b : ℝ → ℝ≥0∞} (hb : Measurable b) (hb₀ : b (-1) = 0) (γ : ℝ)
    {g h : V → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ v : V, ∫⁻ σ : S,
        ENNReal.ofReal (‖v - w‖ ^ γ) * b (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
          (g v * h (postVel v w σ)) ∂sphereMeasure 3) ≤
      (angularMass b * ∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * g v ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (angularMass (fun t => ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) * b t) *
        ∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * h v ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  let μ := (volume : Measure V).prod (sphereMeasure 3)
  let t (x : V × S) := ⟪x.1 - w, (x.2 : V)⟫ / ‖x.1 - w‖
  let B (x : V × S) := ENNReal.ofReal (‖x.1 - w‖ ^ γ) * b (t x)
  let G (x : V × S) := g x.1
  let H (x : V × S) := h (postVel x.1 w x.2)
  have hB : Measurable B := (by fun_prop : Measurable fun x : V × S =>
    ENNReal.ofReal (‖x.1 - w‖ ^ γ)).mul (hb.comp (by unfold t; fun_prop))
  have hG : Measurable G := hg.comp measurable_fst
  have hH : Measurable H := hh.comp (by fun_prop)
  have hCS := Inequalities.lintegral_mul_mul_le (μ := μ)
    hB.aemeasurable hG.aemeasurable hH.aemeasurable
  have hpair : Measurable (fun x => B x * (G x * H x)) := hB.mul (hG.mul hH)
  have hg₂ : Measurable (fun x => B x * G x ^ (2 : ℝ)) := hB.mul (hG.pow_const (2 : ℝ))
  have hh₂ : Measurable (fun x => B x * H x ^ (2 : ℝ)) := hB.mul (hH.pow_const (2 : ℝ))
  dsimp only [μ] at hCS
  rw [lintegral_prod _ hpair.aemeasurable, lintegral_prod _ hg₂.aemeasurable,
    lintegral_prod _ hh₂.aemeasurable] at hCS
  have hgin : (∫⁻ v : V, ∫⁻ σ : S, B (v, σ) * G (v, σ) ^ (2 : ℝ) ∂sphereMeasure 3) =
      angularMass b * ∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * g v ^ (2 : ℝ) := by
    refine (lintegral_congr_ae ?_).trans (lintegral_const_mul _ (by fun_prop))
    filter_upwards [Measure.ae_ne volume w] with v hv
    let c := ENNReal.ofReal (‖v - w‖ ^ γ) * g v ^ (2 : ℝ)
    have hbv : Measurable (fun σ : S => b (t (v, σ))) := hb.comp (by unfold t; fun_prop)
    have hfactor (σ : S) : B (v, σ) * G (v, σ) ^ (2 : ℝ) = b (t (v, σ)) * c := by
      dsimp only [B, G, c]
      rw [mul_assoc, mul_left_comm]
    simp_rw [hfactor]
    rw [lintegral_mul_const _ hbv, lintegral_angular_eq_mass hv hb]
  have hhout := lintegral_lintegral_power_mul_comp_postVel_incoming w hb hb₀ γ
    (hh.pow_const (2 : ℝ))
  have hHout : (∫⁻ v : V, ∫⁻ σ : S, B (v, σ) * H (v, σ) ^ (2 : ℝ) ∂sphereMeasure 3) =
      angularMass (fun t => ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) * b t) *
        ∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * h v ^ (2 : ℝ) := hhout
  rw [hgin, hHout] at hCS
  exact hCS

/-- Assume `b` is measurable, `∀ t < 0, b t = 0`, and `0 ≤ γ`. Then `angularMass (fun t =>
ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) * b t)` is bounded above by `ENNReal.ofReal
((Real.sqrt (1 / 2)) ^ (-γ - 3)) * angularMass b`. -/
private theorem regular_angularMass_le {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hb₀ : ∀ t < 0, b t = 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    angularMass (fun t => ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) * b t) ≤
      ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * angularMass b := by
  let c := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))
  change _ ≤ c * angularMass b
  unfold angularMass
  rw [mul_left_comm c, ← lintegral_const_mul _ hb]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t _ => ?_) _
  rcases lt_or_ge t 0 with ht | ht
  · simp [hb₀ t ht]
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 (by norm_num))
      (Real.sqrt_le_sqrt (by linarith)) (by linarith)

/-- The regular collision gain with a measurable forward angular factor is
controlled by its angular mass and one kinetic weight on each velocity factor. -/
theorem lintegral_regular_gain_le {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hb₀ : ∀ t < 0, b t = 0) {γ : ℝ} (hγ : 0 ≤ γ)
    {F G : V → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S,
        ENNReal.ofReal (‖v - w‖ ^ γ) * b (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
          G (postVel v w σ) ∂sphereMeasure 3) * F w) ≤
      ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * angularMass b *
        weightedMass γ G * weightedMass γ F := by
  let a (t : ℝ) := ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) * b t
  let c := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))
  have hm : angularMass a ≤ c * angularMass b := regular_angularMass_le hb hb₀ hγ
  have hreg (w : V) := lintegral_lintegral_power_mul_comp_postVel_incoming w hb
    (hb₀ (-1) (by norm_num)) γ hG
  simp_rw [hreg]
  let L (w : V) := ENNReal.ofReal (bracket w ^ γ)
  have hL : Measurable L := (continuous_bracket_rpow γ).measurable.ennreal_ofReal
  have hw (w : V) : (∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ) * G v) ≤ L w * weightedMass γ G := by
    unfold weightedMass
    have hLG : Measurable (fun v => L v * G v) := hL.mul hG
    change _ ≤ L w * ∫⁻ v, L v * G v
    rw [← lintegral_const_mul _ hLG]
    apply lintegral_mono
    intro v
    have h := ENNReal.ofReal_le_ofReal (norm_sub_rpow_le_bracket_mul hγ v w)
    rw [ENNReal.ofReal_mul (bracket_rpow_nonneg v γ)] at h
    exact (mul_le_mul_left h (G v)).trans_eq (by dsimp [L]; ac_rfl)
  calc
    _ ≤ ∫⁻ w : V, ((c * angularMass b) * (L w * weightedMass γ G)) * F w :=
      lintegral_mono fun w => mul_le_mul_left (mul_le_mul' hm (hw w)) _
    _ = _ := by
      have h (w : V) : ((c * angularMass b) * (L w * weightedMass γ G)) * F w =
          (c * angularMass b * weightedMass γ G) * (L w * F w) := by ac_rfl
      have hLF : Measurable (fun w => L w * F w) := hL.mul hF
      simp_rw [h]
      rw [lintegral_const_mul _ hLF]
      rfl

/-- At every positive angular cutoff, the gain square is integrable under
the same weighted moments as the loss square. This is the gain integrability
used to apply the scalar cancellation identity in (3.10)–(3.12). -/
theorem integrable_outgoing_sq_angularTruncation {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 ≤ γ)
    {ε : ℝ} (hε : 0 < ε) {F g : V → ℝ} (hF : Measurable F) (hg : Measurable g)
    (hFi : Integrable (fun w => bracket w ^ γ * |F w|))
    (hgi : Integrable (fun v => bracket v ^ γ * g v ^ 2)) :
    Integrable (fun x : (V × V) × S => F x.1.2 * g (postVel x.1.1 x.1.2 x.2) ^ 2)
      (K.angularTruncation ε).collisionMeasure := by
  let J := K.angularTruncation ε
  let b (t : ℝ) := if t < 0 then 0 else ENNReal.ofReal (J.ang t)
  let a (t : ℝ) := ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) * b t
  let D := angularMass a
  have hJ := K.measurable_angularTruncation_ang hK.measurable_ang ε
  have hb : Measurable b := Measurable.ite measurableSet_Iio measurable_const hJ.ennreal_ofReal
  have hfwdJ := hfwd.angularTruncation ε
  have hb₀ (t : ℝ) (ht : t < 0) : b t = 0 := if_pos ht
  have hbe (t : ℝ) (ht : -1 ≤ t) : b t = ENNReal.ofReal (J.ang t) := by
    by_cases hn : t < 0
    · rw [hb₀ _ hn]
      have hangle := Real.arccos_lt_arccos ht hn (by norm_num)
      rw [Real.arccos_zero] at hangle
      rw [← Real.cos_arccos ht (by linarith : t ≤ 1),
        hfwdJ _ ⟨hangle, Real.arccos_le_pi _⟩, ENNReal.ofReal_zero]
    · exact if_neg hn
  obtain ⟨e, he⟩ := exists_norm_eq V (by norm_num : 0 ≤ (1 : ℝ))
  have hmass : angularMass b < ⊤ := by
    have he₀ : e ≠ 0 := by intro h; simp [h] at he
    have he' := lintegral_angular_eq_mass (w := 0) he₀ hb
    simp only [sub_zero, he, div_one] at he'
    rw [← he']
    have heq (σ : S) : b ⟪e, (σ : V)⟫ = ENNReal.ofReal (J.ang ⟪e, (σ : V)⟫) := by
      apply hbe
      simpa only [he, div_one] using (abs_le.mp (abs_inner_div_norm_le_one e
        (norm_eq_of_mem_sphere σ))).1
    simp_rw [heq]
    exact (hK.lintegral_sphere_angularTruncation_le (by norm_num) he hε).trans_lt (by finiteness)
  have hD : D < ⊤ := by
    let c := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))
    have hca : D ≤ c * angularMass b := by
      unfold D angularMass
      rw [mul_left_comm c, ← lintegral_const_mul _ hb]
      refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t _ => ?_) _
      rcases lt_or_ge t 0 with ht | ht
      · simp [a, hb₀ t ht]
      · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 (by norm_num))
          (Real.sqrt_le_sqrt (by linarith)) (by linarith)
    exact hca.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass)
  let Z := (V × V) × S
  let R (x : Z) := F x.1.2 * g (postVel x.1.1 x.1.2 x.2) ^ 2
  let U (x : Z) := ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) *
    b (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
    ENNReal.ofReal (g (postVel x.1.1 x.1.2 x.2) ^ 2) * ENNReal.ofReal (|F x.1.2|)
  have hR : Measurable R := (hF.comp (by fun_prop)).mul ((hg.comp (by fun_prop)).pow_const 2)
  have hU : Measurable U :=
    (((by fun_prop : Measurable fun x : Z => ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ)).mul
      (hb.comp (by fun_prop))).mul ((hg.comp (by fun_prop)).pow_const (2 : ℕ)).ennreal_ofReal).mul
      (continuous_abs.measurable.comp (hF.comp (by fun_prop))).ennreal_ofReal
  rw [integrable_collisionMeasure_iff J hk hJ]
  refine ⟨((J.measurable_B_comp hk hJ (by fun_prop) (by fun_prop)).smul hR).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hpoint (x : Z) : ENNReal.ofReal ‖J.B (x.1.1 - x.1.2) x.2 • R x‖ = U x := by
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (J.B_nonneg _ _)]
    unfold R U CollisionKernel.B
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _),
      show J.kin ‖x.1.1 - x.1.2‖ = ‖x.1.1 - x.1.2‖ ^ γ from hkin _ (norm_nonneg _),
      ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (J.ang_nonneg _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_mul (abs_nonneg _)]
    rw [hbe _ (abs_le.mp (abs_inner_div_norm_le_one _ (norm_eq_of_mem_sphere x.2))).1]
    ac_rfl
  change (∫⁻ x : Z, ENNReal.ofReal ‖J.B (x.1.1 - x.1.2) x.2 • R x‖
    ∂(volume.prod volume).prod (sphereMeasure 3)) < ⊤
  simp_rw [hpoint]
  let e₁ : Z ≃ᵐ V × (V × S) :=
    ((MeasurableEquiv.prodComm : (V × V) ≃ᵐ (V × V)).prodCongr
      (MeasurableEquiv.refl S)).trans MeasurableEquiv.prodAssoc
  have he₁ : MeasurePreserving e₁ ((volume.prod volume).prod (sphereMeasure 3))
      (volume.prod (volume.prod (sphereMeasure 3))) :=
    (measurePreserving_prodAssoc volume volume (sphereMeasure 3)).comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))
  have hU' : Measurable (fun x => U (e₁.symm x)) := hU.comp e₁.symm.measurable
  rw [← (he₁.symm e₁).lintegral_comp hU, lintegral_prod _ hU'.aemeasurable]
  have hins (w : V) : (∫⁻ x : V × S, U (e₁.symm (w, x)) ∂volume.prod (sphereMeasure 3)) =
      (D * ∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (g v ^ 2)) *
        ENNReal.ofReal (|F w|) := by
    let A (x : V × S) := ENNReal.ofReal (‖x.1 - w‖ ^ γ) *
      b (⟪x.1 - w, (x.2 : V)⟫ / ‖x.1 - w‖) * ENNReal.ofReal (g (postVel x.1 w x.2) ^ 2)
    have hA : Measurable A := (by fun_prop : Measurable fun x : V × S =>
      ENNReal.ofReal (‖x.1 - w‖ ^ γ)).mul (hb.comp (by fun_prop)) |>.mul
        (((hg.comp (by fun_prop)).pow_const (2 : ℕ)).ennreal_ofReal)
    change (∫⁻ x : V × S, A x * ENNReal.ofReal (|F w|) ∂volume.prod (sphereMeasure 3)) = _
    rw [lintegral_mul_const _ hA, lintegral_prod _ hA.aemeasurable]
    exact congrArg (· * ENNReal.ofReal (|F w|))
      (lintegral_lintegral_power_mul_comp_postVel_incoming w hb (hb₀ _ (by norm_num)) γ
        ((hg.pow_const (2 : ℕ)).ennreal_ofReal))
  simp_rw [hins]
  let M := ∫⁻ v : V, ENNReal.ofReal (bracket v ^ γ * g v ^ 2)
  have hmg : Measurable (fun v => ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) :=
    ((continuous_bracket_rpow γ).measurable.mul (hg.pow_const (2 : ℕ))).ennreal_ofReal
  have hM : M < ⊤ := by
    unfold M
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun v =>
      mul_nonneg (bracket_rpow_nonneg v γ) (sq_nonneg _))]
    exact ENNReal.ofReal_lt_top
  have hi (w : V) : (∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (g v ^ 2)) ≤
      ENNReal.ofReal (bracket w ^ γ) * M := by
    unfold M
    rw [← lintegral_const_mul _ hmg]
    apply lintegral_mono
    intro v
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (norm_sub_rpow_le_bracket_mul hγ v w))
      _).trans_eq ?_
    dsimp only
    rw [ENNReal.ofReal_mul (bracket_rpow_nonneg v γ), ENNReal.ofReal_mul (bracket_rpow_nonneg v γ)]
    ac_rfl
  refine (lintegral_mono fun w => mul_le_mul_left (mul_le_mul_right (hi w) D) _).trans_lt ?_
  have hre (w : V) : D * (ENNReal.ofReal (bracket w ^ γ) * M) * ENNReal.ofReal (|F w|) =
      (D * M) * ENNReal.ofReal (bracket w ^ γ * |F w|) := by
    rw [ENNReal.ofReal_mul (bracket_rpow_nonneg w γ)]
    ac_rfl
  simp_rw [hre]
  have hmF : Measurable (fun w => ENNReal.ofReal (bracket w ^ γ * |F w|)) :=
    ((continuous_bracket_rpow γ).measurable.mul (continuous_abs.measurable.comp hF)).ennreal_ofReal
  rw [lintegral_const_mul _ hmF,
    ← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ fun w =>
      mul_nonneg (bracket_rpow_nonneg w γ) (abs_nonneg _))]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hD hM) ENNReal.ofReal_lt_top

/-- The spherical angular moment with power `a` of the deviation angle. -/
def commutatorAngularMoment (K : CollisionKernel 3) (a : ℝ) : ℝ≥0∞ :=
  angularMass (fun t => ENNReal.ofReal (K.ang t * Real.arccos t ^ a))

/-- The angular kernel weighted by the scattering angle to power `a` on the forward hemisphere and
zero on the backward hemisphere. -/
private def forwardAngularPower (K : CollisionKernel 3) (a t : ℝ) : ℝ≥0∞ :=
  if t < 0 then 0 else ENNReal.ofReal (K.ang t * Real.arccos t ^ a)

/-- If `K` is forward supported and `-1 ≤ t`, then `forwardAngularPower K a t` equals the
nonnegative extended-real value of `K.ang t * Real.arccos t ^ a`. -/
private theorem forwardAngularPower_eq {K : CollisionKernel 3} (hfwd : IsForwardSupported K)
    (a : ℝ) {t : ℝ} (ht : -1 ≤ t) :
    forwardAngularPower K a t = ENNReal.ofReal (K.ang t * Real.arccos t ^ a) := by
  by_cases hn : t < 0
  · rw [forwardAngularPower, if_pos hn]
    have hangle := Real.arccos_lt_arccos ht hn (by norm_num)
    rw [Real.arccos_zero] at hangle
    have hz : K.ang t = 0 := by
      rw [← Real.cos_arccos ht (by linarith : t ≤ 1), hfwd _ ⟨hangle, Real.arccos_le_pi _⟩]
    simp [hz]
  · exact if_neg hn

/-- If `K.ang` is measurable, then `forwardAngularPower K a` is measurable. -/
private theorem measurable_forwardAngularPower {K : CollisionKernel 3}
    (hb : Measurable K.ang) (a : ℝ) : Measurable (forwardAngularPower K a) :=
  Measurable.ite measurableSet_Iio measurable_const
    (hb.mul (Real.continuous_arccos.measurable.pow_const a)).ennreal_ofReal

/-- If `K` is forward supported, then `angularMass (forwardAngularPower K a)` equals
`commutatorAngularMoment K a`. -/
private theorem angularMass_forwardAngularPower {K : CollisionKernel 3}
    (hfwd : IsForwardSupported K) (a : ℝ) :
    angularMass (forwardAngularPower K a) = commutatorAngularMoment K a := by
  unfold angularMass commutatorAngularMoment
  congr 1
  exact setLIntegral_congr_fun measurableSet_Ioo
    (fun t ht => forwardAngularPower_eq hfwd a ht.1.le)

/-- Assume `HasAngularTailBound K s C`, `K` is forward supported, `0 < a`, and `2 * s < a`. Then
there exists `b : ℝ → ℝ≥0∞` such that `b` is measurable and `(∀ t < 0, b t = 0)` and `angularMass
b` is finite and for every `t ≥ -1`, `b t` equals the nonnegative extended-real value of `K.ang t
* Real.arccos t ^ a`. -/
private theorem exists_forward_angularPower {K : CollisionKernel 3}
    {s a : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (ha₀ : 0 < a) (ha : 2 * s < a) :
    ∃ b : ℝ → ℝ≥0∞, Measurable b ∧ (∀ t < 0, b t = 0) ∧ angularMass b ≠ ⊤ ∧
      ∀ t ≥ -1, b t = ENNReal.ofReal (K.ang t * Real.arccos t ^ a) := by
  let b := forwardAngularPower K a
  have hb := measurable_forwardAngularPower hK.measurable_ang a
  have hb₀ (t : ℝ) (ht : t < 0) : b t = 0 := if_pos ht
  have hbe (t : ℝ) (ht : -1 ≤ t) := forwardAngularPower_eq hfwd a ht
  obtain ⟨e, he⟩ := exists_norm_eq V (by norm_num : 0 ≤ (1 : ℝ))
  have he₀ : e ≠ 0 := by intro h; simp [h] at he
  have hmass := lintegral_angular_eq_mass (w := 0) he₀ hb
  simp only [sub_zero, he, div_one] at hmass
  have heq (σ : S) : forwardAngularPower K a ⟪e, (σ : V)⟫ =
      ENNReal.ofReal (K.ang ⟪e, (σ : V)⟫ * Real.arccos ⟪e, (σ : V)⟫ ^ a) := by
    apply hbe
    simpa only [he, div_one] using (abs_le.mp (abs_inner_div_norm_le_one e
      (norm_eq_of_mem_sphere σ))).1
  simp_rw [heq] at hmass
  have hmass' : angularMass b < ⊤ := by
    rw [← hmass]
    exact (hK.lintegral_sphere_arccos_rpow_le (by norm_num) he ha₀ ha).trans_lt (by finiteness)
  exact ⟨b, hb, hb₀, hmass'.ne, hbe⟩

/-- Tail control gives a finite angular moment above the angular singularity order. -/
theorem commutatorAngularMoment_ne_top {K : CollisionKernel 3}
    {s a : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (ha₀ : 0 < a) (ha : 2 * s < a) :
    commutatorAngularMoment K a ≠ ⊤ := by
  obtain ⟨b, _, _, hB, he⟩ := exists_forward_angularPower hK hfwd ha₀ ha
  have hEq : angularMass b = commutatorAngularMoment K a := by
    unfold angularMass commutatorAngularMoment
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioo (fun t ht => he t ht.1.le)
  exact hEq ▸ hB

/-- Gain estimate with the angular moment factored explicitly. -/
theorem lintegral_angular_power_gain_le {K : CollisionKernel 3}
    {γ a : ℝ} (hKm : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hγ : 0 ≤ γ) :
    ∀ {F G : V → ℝ≥0∞}, Measurable F → Measurable G →
      (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (K.ang t * Real.arccos t ^ a) *
            G (postVel v w σ) ∂sphereMeasure 3) * F w) ≤
        ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K a *
          weightedMass γ G * weightedMass γ F := by
  intro F G hF hG
  let b := forwardAngularPower K a
  have hb := measurable_forwardAngularPower hKm a
  have hb₀ (t : ℝ) (ht : t < 0) : b t = 0 := if_pos ht
  have hbe (t : ℝ) (ht : -1 ≤ t) := forwardAngularPower_eq hfwd a ht
  have hb' (v w : V) (σ : S) : forwardAngularPower K a (⟪v - w, (σ : V)⟫ / ‖v - w‖) =
      ENNReal.ofReal (K.ang (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
        Real.arccos (⟪v - w, (σ : V)⟫ / ‖v - w‖) ^ a) :=
    hbe _ (abs_le.mp (abs_inner_div_norm_le_one _ (norm_eq_of_mem_sphere σ))).1
  simpa only [hb', angularMass_forwardAngularPower hfwd a]
    using lintegral_regular_gain_le hb hb₀ hγ hF hG

/-- The outgoing factor in (3.10) is controlled as soon as its angular
power exceeds twice the original angular order. -/
theorem exists_lintegral_angular_power_gain_le {K : CollisionKernel 3}
    {s γ a : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hγ : 0 ≤ γ) (ha₀ : 0 < a) (ha : 2 * s < a) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {F G : V → ℝ≥0∞}, Measurable F → Measurable G →
      (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (K.ang t * Real.arccos t ^ a) *
            G (postVel v w σ) ∂sphereMeasure 3) * F w) ≤
        D * weightedMass γ G * weightedMass γ F := by
  have hm := commutatorAngularMoment_ne_top hK hfwd ha₀ ha
  exact ⟨ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K a,
    by finiteness, lintegral_angular_power_gain_le hK.measurable_ang hfwd hγ⟩

/-- The regular collision pairing is bounded by the weighted masses of the two tests and the
background. -/
private theorem lintegral_regular_pairing_le {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hb₀ : ∀ t < 0, b t = 0) {γ : ℝ} (hγ : 0 ≤ γ)
    {F g h : V → ℝ≥0∞} (hF : Measurable F) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S,
        ENNReal.ofReal (‖v - w‖ ^ γ) * b (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
          (g v * h (postVel v w σ)) ∂sphereMeasure 3) * F w) ≤
      (ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ) * angularMass b *
        (weightedMass γ (fun v => g v ^ (2 : ℝ))) ^ (1 / 2 : ℝ) *
        (weightedMass γ (fun v => h v ^ (2 : ℝ))) ^ (1 / 2 : ℝ) * weightedMass γ F := by
  let c := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))
  let A := angularMass b
  let L (w : V) := ENNReal.ofReal (bracket w ^ γ)
  let P := weightedMass γ (fun v => g v ^ (2 : ℝ))
  let Q := weightedMass γ (fun v => h v ^ (2 : ℝ))
  let B := c ^ (1 / 2 : ℝ) * A * P ^ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ)
  have hL : Measurable L := (continuous_bracket_rpow γ).measurable.ennreal_ofReal
  have hmass (w : V) {U : V → ℝ≥0∞} (hU : Measurable U) :
      (∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ) * U v) ≤ L w * weightedMass γ U := by
    change _ ≤ L w * ∫⁻ v, L v * U v
    have hm : Measurable (fun v => L v * U v) := hL.mul hU
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro v
    have hbnd := ENNReal.ofReal_le_ofReal (norm_sub_rpow_le_bracket_mul hγ v w)
    rw [ENNReal.ofReal_mul (bracket_rpow_nonneg v γ)] at hbnd
    exact (mul_le_mul_left hbnd (U v)).trans_eq (by dsimp [L]; ac_rfl)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsquare (z : ℝ≥0∞) : z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hhalf hhalf]
    norm_num
  have hpoint (w : V) : (∫⁻ v : V, ∫⁻ σ : S,
        ENNReal.ofReal (‖v - w‖ ^ γ) * b (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
          (g v * h (postVel v w σ)) ∂sphereMeasure 3) ≤ B * L w := by
    refine (lintegral_incoming_mul_outgoing_le w hb (hb₀ (-1) (by norm_num)) γ hg hh).trans ?_
    refine (mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul_right (hmass w (hg.pow_const _)) A)
      hhalf) (ENNReal.rpow_le_rpow (mul_le_mul' (regular_angularMass_le hb hb₀ hγ)
      (hmass w (hh.pow_const _))) hhalf)).trans_eq ?_
    change (A * (L w * P)) ^ (1 / 2 : ℝ) * ((c * A) * (L w * Q)) ^ (1 / 2 : ℝ) = B * L w
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hhalf, B]
    calc
      _ = c ^ (1 / 2 : ℝ) * (A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) *
          Q ^ (1 / 2 : ℝ) * (L w ^ (1 / 2 : ℝ) * L w ^ (1 / 2 : ℝ)) := by ac_rfl
      _ = _ := by rw [hsquare, hsquare]
  refine (lintegral_mono (g := fun w => (B * L w) * F w) fun w =>
    mul_le_mul_left (hpoint w) _).trans_eq ?_
  simp only [mul_assoc]
  have hLF : Measurable (fun w => L w * F w) := hL.mul hF
  rw [lintegral_const_mul _ hLF]
  change B * weightedMass γ F = _
  simp only [B, c, A, P, Q, mul_assoc]

/-- The regular pairing for a power of the deviation angle above the
threshold of the angular tail. The first input uses a velocity moment and
the other two inputs use square integrals at half the kinetic weight. -/
theorem lintegral_angular_power_pairing_le {K : CollisionKernel 3}
    {γ a : ℝ} (hKm : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hγ : 0 ≤ γ) :
    ∀ {F g h : V → ℝ≥0∞}, Measurable F → Measurable g → Measurable h →
      (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (K.ang t * Real.arccos t ^ a) *
            (g v * h (postVel v w σ)) ∂sphereMeasure 3) * F w) ≤
        (ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ) *
          commutatorAngularMoment K a * (weightedMass γ (fun v => g v ^ (2 : ℝ))) ^ (1 / 2 : ℝ) *
          (weightedMass γ (fun v => h v ^ (2 : ℝ))) ^ (1 / 2 : ℝ) * weightedMass γ F := by
  intro F g h hF hg hh
  let b := forwardAngularPower K a
  have hb := measurable_forwardAngularPower hKm a
  have hb₀ (t : ℝ) (ht : t < 0) : b t = 0 := if_pos ht
  have hbe (t : ℝ) (ht : -1 ≤ t) := forwardAngularPower_eq hfwd a ht
  have he (v w : V) (σ : S) : forwardAngularPower K a (⟪v - w, (σ : V)⟫ / ‖v - w‖) =
      ENNReal.ofReal (K.ang (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
        Real.arccos (⟪v - w, (σ : V)⟫ / ‖v - w‖) ^ a) :=
    hbe _ (abs_le.mp (abs_inner_div_norm_le_one _ (norm_eq_of_mem_sphere σ))).1
  simpa only [he, angularMass_forwardAngularPower hfwd a]
    using lintegral_regular_pairing_le hb hb₀ hγ hF hg hh

/-- The angular-power collision pairing has a weighted velocity bound under the angular moment
hypothesis. -/
theorem exists_lintegral_angular_power_pairing_le {K : CollisionKernel 3}
    {s γ a : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hγ : 0 ≤ γ) (ha₀ : 0 < a) (ha : 2 * s < a) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {F g h : V → ℝ≥0∞}, Measurable F → Measurable g → Measurable h →
      (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (K.ang t * Real.arccos t ^ a) *
            (g v * h (postVel v w σ)) ∂sphereMeasure 3) * F w) ≤
        D * (weightedMass γ (fun v => g v ^ (2 : ℝ))) ^ (1 / 2 : ℝ) *
          (weightedMass γ (fun v => h v ^ (2 : ℝ))) ^ (1 / 2 : ℝ) * weightedMass γ F := by
  have hM := commutatorAngularMoment_ne_top hK hfwd ha₀ ha
  exact ⟨(ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ) *
      commutatorAngularMoment K a,
    by finiteness, lintegral_angular_power_pairing_le hK.measurable_ang hfwd hγ⟩

/-- If `-1 ≤ t` and `t ≤ 1`, then `sinHalf t` equals `Real.sin (Real.arccos t / 2)`. -/
private theorem sinHalf_eq_sin {t : ℝ} (ht₀ : -1 ≤ t) (ht₁ : t ≤ 1) :
    sinHalf t = Real.sin (Real.arccos t / 2) := by
  rw [Real.sin_half_eq_sqrt (Real.arccos_nonneg _) (by linarith [Real.arccos_le_pi t, Real.pi_pos]),
    Real.cos_arccos ht₀ ht₁]
  rfl

/-- The exact angular coefficient of AMSY (3.3). -/
def partnerAngularMoment (K : CollisionKernel 3) (γ k : ℝ) : ℝ≥0∞ :=
  angularMass (fun t => ENNReal.ofReal (K.ang t * sinHalf t ^ (k - (3 + γ) / 2)))

/-- A partner angular power of at least two is controlled by the second moment. -/
theorem partnerAngularMoment_le_second (K : CollisionKernel 3) {γ k : ℝ}
    (hk : 2 ≤ k - (3 + γ) / 2) :
    partnerAngularMoment K γ k ≤ commutatorAngularMoment K 2 := by
  unfold partnerAngularMoment commutatorAngularMoment angularMass
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) _
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (K.ang_nonneg _)
  rw [sinHalf_eq_sin ht.1.le ht.2.le]
  have hθ : 0 ≤ Real.arccos t := Real.arccos_nonneg _
  have hsin : 0 ≤ Real.sin (Real.arccos t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.arccos_le_pi t, Real.pi_pos])
  exact (Real.rpow_le_rpow_of_exponent_ge' hsin (Real.sin_le_one _) (by norm_num) hk).trans
    (Real.rpow_le_rpow hsin
      ((Real.sin_le (by linarith : 0 ≤ Real.arccos t / 2)).trans (by linarith))
      (by norm_num))



/-- The angular coefficient of the pure partner term is finite at the
threshold coming from the singular change of variables. -/
theorem partnerAngularMoment_ne_top {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs : 0 ≤ s) (hk : (3 + γ) / 2 + 2 * s < k) : partnerAngularMoment K γ k ≠ ⊤ := by
  let p := k - (3 + γ) / 2
  have hp : 0 < p := by dsimp [p]; linarith
  obtain ⟨b, _, _, hB, hb⟩ := exists_forward_angularPower hK hfwd hp (by dsimp [p]; linarith)
  apply ne_top_of_le_ne_top hB
  unfold partnerAngularMoment angularMass
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) _
  rw [hb t ht.1.le]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (K.ang_nonneg _)
  apply Real.rpow_le_rpow (Real.sqrt_nonneg _) _ hp.le
  change sinHalf t ≤ Real.arccos t
  rw [sinHalf_eq_sin ht.1.le ht.2.le]
  exact (Real.sin_le (by linarith [Real.arccos_nonneg t] : 0 ≤ Real.arccos t / 2)).trans
    (by linarith [Real.arccos_nonneg t])

/-- The untruncated pure partner term (3.3). The grazing angle contributes
zero because the polynomial angular power is positive. -/
theorem lintegral_commutator_partner_weight_angle_le {K : CollisionKernel 3}
    (hb : Measurable K.ang) {γ k : ℝ} (hγ : 0 ≤ γ) (hk : 0 < k)
    {f g h : V → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (K.ang t) *
          ENNReal.ofReal (Real.sin (Real.arccos t / 2) ^ k) *
          g v * f w * h (postVel v w σ) ∂sphereMeasure 3) ≤
      partnerAngularMoment K γ k * weightedMass γ g *
        (weightedMass γ (fun w => f w ^ 2)) ^ (1 / 2 : ℝ) *
        (weightedMass γ (fun w => h w ^ 2)) ^ (1 / 2 : ℝ) := by
  let b (t : ℝ) := if t < 1 then ENNReal.ofReal (K.ang t) else 0
  have hm : Measurable b := Measurable.ite measurableSet_Iio hb.ennreal_ofReal measurable_const
  have hb₀ : b 1 = 0 := if_neg (lt_irrefl _)
  have he : angularMass (fun t => b t * ENNReal.ofReal (sinHalf t ^ (k - (3 + γ) / 2))) =
      partnerAngularMoment K γ k := by
    unfold partnerAngularMoment angularMass
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [show b t = ENNReal.ofReal (K.ang t) from if_pos ht.2, ← ENNReal.ofReal_mul (K.ang_nonneg _)]
  rw [← he]
  refine (le_of_eq ?_).trans (lintegral_commutator_partner_weight_le hm hb₀ hγ hf hg hh)
  refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
  let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
  have ht := abs_le.mp (abs_inner_div_norm_le_one (v - w) (norm_eq_of_mem_sphere σ))
  change _ * ENNReal.ofReal (K.ang t) * ENNReal.ofReal (Real.sin (Real.arccos t / 2) ^ k) *
    _ * _ * _ = _ * b t * ENNReal.ofReal (sinHalf t ^ k) * _ * _ * _
  rw [sinHalf_eq_sin ht.1 ht.2]
  rcases ht.2.lt_or_eq with h | h
  · rw [show b t = ENNReal.ofReal (K.ang t) from if_pos h]
  · change t = 1 at h
    simp [h, b, Real.zero_rpow hk.ne']

/-- `weightedMass p (fun v => ENNReal.ofReal (|f v|))` equals the $L^1$ seminorm of `fun v =>
bracket v ^ p * f v` for `volume`. -/
private theorem weightedMass_abs_eq (p : ℝ) (f : V → ℝ) :
    weightedMass p (fun v => ENNReal.ofReal (|f v|)) =
      eLpNorm (fun v => bracket v ^ p * f v) 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  refine lintegral_congr fun v => ?_
  dsimp only
  rw [← ofReal_norm, norm_mul, Real.norm_eq_abs, abs_of_nonneg (bracket_rpow_nonneg _ _),
    ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
  rw [Real.norm_eq_abs]

/-- `(weightedMass p (fun v => ENNReal.ofReal (|f v|) ^ (2 : ℝ))) ^ (1 / 2 : ℝ)` equals the $L^2$
seminorm of `fun v => bracket v ^ (p / 2) * f v` for `volume`. -/
private theorem weightedMass_abs_sq_eq (p : ℝ) (f : V → ℝ) :
    (weightedMass p (fun v => ENNReal.ofReal (|f v|) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) =
      eLpNorm (fun v => bracket v ^ (p / 2) * f v) 2 volume := by
  have he : weightedMass p (fun v => ENNReal.ofReal (|f v|) ^ (2 : ℝ)) =
      eLpNorm (fun v => bracket v ^ (p / 2) * f v) 2 volume ^ 2 := by
    rw [eLpNorm_two_sq]
    refine lintegral_congr fun v => ?_
    dsimp only
    rw [ENNReal.rpow_two, ← ofReal_norm, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _),
      Real.norm_eq_abs, ← ENNReal.ofReal_pow (mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _)),
      mul_pow, ← Real.rpow_natCast (bracket v ^ (p / 2)) 2, ← Real.rpow_mul (bracket_pos v).le,
      show p / 2 * ↑(2 : ℕ) = p by norm_num, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
      ENNReal.ofReal_pow (abs_nonneg _)]
  rw [he, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- The absolute angular gain with unit kinetic factor and two (L^1) inputs. -/
theorem lintegral_angular_power_gain_abs_le {K : CollisionKernel 3} {a : ℝ}
    (hb : Measurable K.ang) (hfwd : IsForwardSupported K)
    {F G : V → ℝ} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S,
      let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
      ENNReal.ofReal (K.ang t * Real.arccos t ^ a * |G (postVel v w σ)|)
        ∂sphereMeasure 3) * ENNReal.ofReal |F w|) ≤
      ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-3 : ℝ)) * commutatorAngularMoment K a *
        eLpNorm G 1 volume * eLpNorm F 1 volume := by
  have h := lintegral_angular_power_gain_le (K := K) (a := a) (γ := 0) hb hfwd le_rfl
    (continuous_abs.measurable.comp hF).ennreal_ofReal
    (continuous_abs.measurable.comp hG).ennreal_ofReal
  change _ ≤ _ * weightedMass 0 (fun v => ENNReal.ofReal |G v|) *
    weightedMass 0 (fun v => ENNReal.ofReal |F v|) at h
  rw [weightedMass_abs_eq, weightedMass_abs_eq] at h
  simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul, neg_zero,
    zero_sub, ← ENNReal.ofReal_mul (mul_nonneg
      (K.ang_nonneg _) (Real.rpow_nonneg (Real.arccos_nonneg _) _))] at h
  exact h

/-- The regular monomials in (3.5)–(3.9), with the kinetic weight split
between the partner moment and the incoming and outgoing square norms. -/
theorem lintegral_angular_power_pairing_abs_le {K : CollisionKernel 3}
    {γ a : ℝ} (hKm : Measurable K.ang) (hfwd : IsForwardSupported K)
    (hγ : 0 ≤ γ) :
    ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          ENNReal.ofReal (‖v - w‖ ^ γ * (K.ang t * Real.arccos t ^ a) *
            (|g v| * |h (postVel v w σ)|)) ∂sphereMeasure 3) * ENNReal.ofReal (|f w|)) ≤
        (ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ) *
          commutatorAngularMoment K a * eLpNorm (fun v => bracket v ^ (γ / 2) * g v) 2 volume *
          eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume *
          eLpNorm (fun v => bracket v ^ γ * f v) 1 volume := by
  intro f g h hf hg hh
  have hm {F : V → ℝ} (hF : Measurable F) : Measurable (fun v => ENNReal.ofReal |F v|) :=
    (continuous_abs.measurable.comp hF).ennreal_ofReal
  have he := lintegral_angular_power_pairing_le (a := a) hKm hfwd hγ (hm hf) (hm hg) (hm hh)
  rw [weightedMass_abs_sq_eq, weightedMass_abs_sq_eq, weightedMass_abs_eq] at he
  refine (le_of_eq ?_).trans he
  refine lintegral_congr fun w => congrArg (· * ENNReal.ofReal |f w|) ?_
  refine lintegral_congr fun v => lintegral_congr fun σ => ?_
  let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
  have h₁ : 0 ≤ ‖v - w‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  have h₂ : 0 ≤ K.ang t * Real.arccos t ^ a :=
    mul_nonneg (K.ang_nonneg _) (Real.rpow_nonneg (Real.arccos_nonneg _) _)
  dsimp only
  rw [ENNReal.ofReal_mul (mul_nonneg h₁ h₂), ENNReal.ofReal_mul h₁,
    ENNReal.ofReal_mul (abs_nonneg _)]

/-- The angular-power collision pairing has a weighted velocity bound under the angular moment
hypothesis. -/
theorem exists_lintegral_angular_power_pairing_abs_le {K : CollisionKernel 3}
    {s γ a : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hγ : 0 ≤ γ) (ha₀ : 0 < a) (ha : 2 * s < a) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      (∫⁻ w : V, (∫⁻ v : V, ∫⁻ σ : S,
          let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
          ENNReal.ofReal (‖v - w‖ ^ γ * (K.ang t * Real.arccos t ^ a) *
            (|g v| * |h (postVel v w σ)|)) ∂sphereMeasure 3) * ENNReal.ofReal (|f w|)) ≤
        D * eLpNorm (fun v => bracket v ^ (γ / 2) * g v) 2 volume *
          eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume *
          eLpNorm (fun v => bracket v ^ γ * f v) 1 volume := by
  have hM := commutatorAngularMoment_ne_top hK hfwd ha₀ ha
  exact ⟨(ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3))) ^ (1 / 2 : ℝ) *
      commutatorAngularMoment K a,
    by finiteness, lintegral_angular_power_pairing_abs_le hK.measurable_ang hfwd hγ⟩

/-- The leading pure partner term of (3.3) in real weighted norms. -/
theorem lintegral_commutator_partner_weight_abs_le {K : CollisionKernel 3}
    (hb : Measurable K.ang) {γ k : ℝ} (hγ : 0 ≤ γ) (hk : 0 < k)
    {f g h : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t * Real.sin (Real.arccos t / 2) ^ k *
          |g v| * |f w| * |h (postVel v w σ)|) ∂sphereMeasure 3) ≤
      partnerAngularMoment K γ k * eLpNorm (fun v => bracket v ^ γ * g v) 1 volume *
        eLpNorm (fun v => bracket v ^ (γ / 2) * f v) 2 volume *
        eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume := by
  have hm {F : V → ℝ} (hF : Measurable F) : Measurable (fun v => ENNReal.ofReal |F v|) :=
    (continuous_abs.measurable.comp hF).ennreal_ofReal
  have he := lintegral_commutator_partner_weight_angle_le hb hγ hk (hm hf) (hm hg) (hm hh)
  simp only [← ENNReal.rpow_two, weightedMass_abs_sq_eq, weightedMass_abs_eq] at he
  refine (le_of_eq ?_).trans he
  refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
  let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
  have hs : 0 ≤ Real.sin (Real.arccos t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [Real.arccos_nonneg t]) (by linarith [Real.arccos_le_pi t, Real.pi_pos])
  let z := ‖v - w‖ ^ γ
  let a := K.ang t
  let b := Real.sin (Real.arccos t / 2) ^ k
  have hz : 0 ≤ z := Real.rpow_nonneg (norm_nonneg _) _
  have ha : 0 ≤ a := K.ang_nonneg _
  have hb' : 0 ≤ b := Real.rpow_nonneg hs _
  change ENNReal.ofReal (z * a * b * |g v| * |f w| * |h (postVel v w σ)|) =
    ENNReal.ofReal z * ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal |g v| *
      ENNReal.ofReal |f w| * ENNReal.ofReal |h (postVel v w σ)|
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz ha) hb')
    (abs_nonneg _)) (abs_nonneg _)), ENNReal.ofReal_mul
    (mul_nonneg (mul_nonneg (mul_nonneg hz ha) hb') (abs_nonneg _)),
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hz ha) hb'), ENNReal.ofReal_mul (mul_nonneg hz ha),
    ENNReal.ofReal_mul hz]

/-- The partner kinetic and angular factor is bounded by a sum of bracket weights times powers of
the angular variable. -/
private theorem partner_kinetic_mul_sin_le {γ k : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hk : 0 < k) (hk' : γ < k) (v w : V) (σ : S) :
    let a := Real.sin (deviationAngle (v - w) σ / 2)
    let p := postVel v w σ
    ‖v - w‖ ^ γ * a ^ k ≤
      bracket w ^ (γ / 2) * bracket p ^ (γ / 2) * a ^ (k - γ / 2) +
        bracket v ^ γ * a ^ (k - γ) := by
  intro a p
  have ha₀ : 0 ≤ a := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    all_goals unfold deviationAngle
    · linarith [Real.arccos_nonneg (⟪v - w, (σ : V)⟫ / ‖v - w‖)]
    · linarith [Real.arccos_le_pi (⟪v - w, (σ : V)⟫ / ‖v - w‖), Real.pi_pos]
  rcases ha₀.eq_or_lt with ha | ha
  · rw [← ha, Real.zero_rpow hk.ne', Real.zero_rpow (by linarith : k - γ / 2 ≠ 0),
      Real.zero_rpow (sub_pos.mpr hk').ne']
    simp
  let r := ‖v - w‖
  let xW := bracket w
  let xP := bracket p / a
  let xV := bracket v / a
  have hX : 0 ≤ xW := (bracket_pos _).le
  have hY : 0 ≤ xP := div_nonneg (bracket_pos _).le ha.le
  have hZ : 0 ≤ xV := div_nonneg (bracket_pos _).le ha.le
  have ha₁ : a ≤ 1 := Real.sin_le_one _
  have h₁ : r ≤ xW + xV := by
    have hz : bracket v ≤ xV := (le_div_iff₀ ha).mpr
      (mul_le_of_le_one_right (bracket_pos v).le ha₁)
    have ht := norm_sub_le v w
    dsimp [r, xW]
    linarith [norm_le_bracket v, norm_le_bracket w]
  have h₂ : r ≤ xP + xV := by
    dsimp [xP, xV]
    rw [← add_div]
    apply (le_div_iff₀ ha).mpr
    rw [← norm_postVel_sub_eq_mul_sin_half v w _ (norm_eq_of_mem_sphere σ)]
    exact (norm_sub_le p v).trans (add_le_add (norm_le_bracket _) (norm_le_bracket _))
  have hmin : r - xV ≤ Real.sqrt (xW * xP) := by
    by_cases h : 0 ≤ r - xV
    · apply (Real.le_sqrt h (mul_nonneg hX hY)).mpr
      simpa only [pow_two] using mul_le_mul (show r - xV ≤ xW by linarith)
        (show r - xV ≤ xP by linarith) h hX
    · exact (le_of_not_ge h).trans (Real.sqrt_nonneg _)
  have hkin := (Real.rpow_le_rpow (norm_nonneg _) (show r ≤ Real.sqrt (xW * xP) + xV by linarith)
    hγ).trans (Real.rpow_add_le_add_rpow (Real.sqrt_nonneg _) hZ hγ hγ₁)
  refine (mul_le_mul_of_nonneg_right hkin (Real.rpow_nonneg ha.le _)).trans_eq ?_
  dsimp only [xW, xP, xV]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hX hY),
    show (1 / 2 : ℝ) * γ = γ / 2 by ring,
    Real.mul_rpow (bracket_pos w).le hY, Real.div_rpow (bracket_pos p).le ha.le,
    Real.div_rpow (bracket_pos v).le ha.le, add_mul]
  simp only [Real.rpow_sub ha]
  ring

/-- For a fixed second input, the pure partner term keeps its angular
coefficient times the unweighted mass of that input. The kinetic remainder
uses a lower velocity weight on the first input. -/
theorem lintegral_commutator_partner_weight_split_le {K : CollisionKernel 3}
    (hb : Measurable K.ang) {γ k : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hk : 0 < k) (hk' : γ < k)
    {f g h : V → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ * K.ang t * Real.sin (Real.arccos t / 2) ^ k *
          |g v| * |f w| * |h (postVel v w σ)|) ∂sphereMeasure 3) ≤
      partnerAngularMoment K γ k * eLpNorm g 1 volume *
          eLpNorm (fun v => bracket v ^ (γ / 2) * f v) 2 volume *
          eLpNorm (fun v => bracket v ^ (γ / 2) * h v) 2 volume +
        partnerAngularMoment K 0 (k - γ) *
          eLpNorm (fun v => bracket v ^ γ * g v) 1 volume *
          eLpNorm f 2 volume * eLpNorm h 2 volume := by
  let J := K.angularKernel
  have hJ : Measurable J.ang := hb
  let F (v : V) := bracket v ^ (γ / 2) * f v
  let G (v : V) := bracket v ^ γ * g v
  let H (v : V) := bracket v ^ (γ / 2) * h v
  have hF : Measurable F := (continuous_bracket_rpow _).measurable.mul hf
  have hG : Measurable G := (continuous_bracket_rpow _).measurable.mul hg
  have hH : Measurable H := (continuous_bracket_rpow _).measurable.mul hh
  have h₁ := lintegral_commutator_partner_weight_abs_le (γ := 0) (k := k - γ / 2)
    hJ le_rfl (by linarith) hF hg hH
  have h₂ := lintegral_commutator_partner_weight_abs_le (γ := 0) (k := k - γ)
    hJ le_rfl (sub_pos.mpr hk') hf hG hh
  have he (q : ℝ) : partnerAngularMoment J 0 q = partnerAngularMoment K 0 q := rfl
  have he' : partnerAngularMoment J 0 (k - γ / 2) = partnerAngularMoment K γ k := by
    unfold partnerAngularMoment
    rw [show k - γ / 2 - (3 + 0) / 2 = k - (3 + γ) / 2 by ring]
    rfl
  simp only [Real.rpow_zero, one_mul, zero_div, he'] at h₁
  simp only [Real.rpow_zero, one_mul, zero_div, he] at h₂
  refine le_trans ?_ (add_le_add h₁ h₂)
  let U (x : X) : ℝ≥0∞ := ENNReal.ofReal (K.ang
    (⟪x.1 - x.2.1, (x.2.2 : V)⟫ / ‖x.1 - x.2.1‖) *
    Real.sin (deviationAngle (x.1 - x.2.1) x.2.2 / 2) ^ (k - γ / 2) *
    |g x.1| * |F x.2.1| * |H (postVel x.1 x.2.1 x.2.2)|)
  let W (x : X) : ℝ≥0∞ := ENNReal.ofReal (K.ang
    (⟪x.1 - x.2.1, (x.2.2 : V)⟫ / ‖x.1 - x.2.1‖) *
    Real.sin (deviationAngle (x.1 - x.2.1) x.2.2 / 2) ^ (k - γ) *
    |G x.1| * |f x.2.1| * |h (postVel x.1 x.2.1 x.2.2)|)
  have hmU : Measurable U := by unfold U deviationAngle; fun_prop
  have hmW : Measurable W := by unfold W deviationAngle; fun_prop
  let ν : Measure X := volume.prod (volume.prod (sphereMeasure 3))
  have hI (T : X → ℝ≥0∞) (hT : Measurable T) :
      (∫⁻ x, T x ∂ν) = ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, T (v, w, σ) ∂sphereMeasure 3 := by
    rw [lintegral_prod _ hT.aemeasurable]
    refine lintegral_congr fun v => ?_
    exact lintegral_prod _ (hT.comp (measurable_const.prodMk measurable_id)).aemeasurable
  change _ ≤ (∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, U (v, w, σ) ∂sphereMeasure 3) +
    ∫⁻ v : V, ∫⁻ w : V, ∫⁻ σ : S, W (v, w, σ) ∂sphereMeasure 3
  rw [← hI U hmU, ← hI W hmW, ← lintegral_add_left hmU,
    hI _ (show Measurable (fun x => U x + W x) from hmU.add hmW)]
  refine lintegral_mono fun v => lintegral_mono fun w => lintegral_mono fun σ => ?_
  let p := postVel v w σ
  let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
  let a := Real.sin (Real.arccos t / 2)
  have ha : 0 ≤ a := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [Real.arccos_nonneg t]) (by linarith [Real.arccos_le_pi t, Real.pi_pos])
  change _ ≤ U (v, w, σ) + W (v, w, σ)
  dsimp only [U, W]
  rw [← ENNReal.ofReal_add
    (by positivity [K.ang_nonneg t, Real.rpow_nonneg ha (k - γ / 2)])
    (by positivity [K.ang_nonneg t, Real.rpow_nonneg ha (k - γ)])]
  apply ENNReal.ofReal_le_ofReal
  have ht : ‖v - w‖ ^ γ * a ^ k ≤
      bracket w ^ (γ / 2) * bracket p ^ (γ / 2) * a ^ (k - γ / 2) +
        bracket v ^ γ * a ^ (k - γ) := partner_kinetic_mul_sin_le hγ hγ₁ hk hk' v w σ
  simp only [F, G, H, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)]
  have hm := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (mul_nonneg (mul_nonneg (K.ang_nonneg t) (abs_nonneg (g v)))
      (abs_nonneg (f w))) (abs_nonneg (h p)))
  change ‖v - w‖ ^ γ * a ^ k * _ ≤ _ at hm
  change ‖v - w‖ ^ γ * K.ang t * a ^ k * |g v| * |f w| * |h p| ≤
    K.ang t * a ^ (k - γ / 2) * |g v| * (bracket w ^ (γ / 2) * |f w|) *
      (bracket p ^ (γ / 2) * |h p|) +
    K.ang t * a ^ (k - γ) * (bracket v ^ γ * |g v|) * |f w| * |h p|
  nlinarith only [hm]

/-- The incoming square in (3.16) has the angular mass of the original kernel. -/
theorem lintegral_angular_power_mul_incoming_eq
    (w : V) {b : ℝ → ℝ≥0∞} (hb : Measurable b) (γ : ℝ) {F : V → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ v : V, ∫⁻ σ : S,
        let t := ⟪v - w, (σ : V)⟫ / ‖v - w‖
        ENNReal.ofReal (‖v - w‖ ^ γ) * b t * F v ∂sphereMeasure 3) =
      (ENNReal.ofReal (2 * Real.pi) * (∫⁻ t in Ioo (-1 : ℝ) 1, b t)) *
      ∫⁻ v : V, ENNReal.ofReal (‖v - w‖ ^ γ) * F v := by
  change _ = angularMass b * _
  have hY : Measurable (fun v : V => ENNReal.ofReal (‖v - w‖ ^ γ) * F v) :=
    (by fun_prop : Measurable fun v : V => ENNReal.ofReal (‖v - w‖ ^ γ)).mul hF
  rw [← lintegral_const_mul _ hY]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume w] with v hv
  let t (σ : S) := ⟪v - w, (σ : V)⟫ / ‖v - w‖
  have ht : Measurable t := by unfold t; fun_prop
  have he : (∫⁻ σ : S, b (t σ) ∂sphereMeasure 3) = angularMass b :=
    lintegral_angular_eq_mass hv hb
  calc
    _ = (∫⁻ σ : S, b (t σ) ∂sphereMeasure 3) * (ENNReal.ofReal (‖v - w‖ ^ γ) * F v) := by
      rw [← lintegral_mul_const (f := fun σ => b (t σ)) _ (hb.comp ht)]
      exact lintegral_congr fun σ => by dsimp only [t]; ac_rfl
    _ = _ := by rw [he]

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.ClippedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Gaussian
import PDEResearchLib.Toolkit.Calculus.Differentiation.TaylorSegment
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Involution

/-! # Polar symmetry for the first comparison term in Lemma 4.5 -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff Set

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1

/-- Exchanging the two polar directions leaves the outgoing test velocity
fixed and cancels the odd part of the incoming increment around that midpoint. -/
theorem integral_postVel_increment_eq_half_secondDifference
    (J : CollisionKernel 3) (u : V) (m F : V → ℝ)
    (hi : Integrable (fun x : V × S =>
      J.B x.1 x.2 * F (postVel (u + x.1) u x.2) *
        (m (u + x.1) - m (postVel (u + x.1) u x.2)))
      (volume.prod (sphereMeasure 3))) :
    (∫ x : V × S, J.B x.1 x.2 * F (postVel (u + x.1) u x.2) *
        (m (u + x.1) - m (postVel (u + x.1) u x.2)) ∂(volume.prod (sphereMeasure 3))) =
      (1 / 2 : ℝ) * ∫ x : V × S, J.B x.1 x.2 * F (postVel (u + x.1) u x.2) *
        (m (u + x.1) + m (u + ‖x.1‖ • (x.2 : V)) - 2 * m (postVel (u + x.1) u x.2))
        ∂(volume.prod (sphereMeasure 3)) := by
  let ν : Measure (V × S) := volume.prod (sphereMeasure 3)
  let A (z σ : V) := J.B z σ * F (postVel (u + z) u σ) *
    (m (u + z) - m (postVel (u + z) u σ))
  let D (x : V × S) := J.B x.1 x.2 * F (postVel (u + x.1) u x.2) *
    (m (u + ‖x.1‖ • (x.2 : V)) - m (postVel (u + x.1) u x.2))
  have hswap := PDEResLib.integral_prod_toSphere_swap (F := A) hi
  have heq : (fun x : V × S => A (‖x.1‖ • (x.2 : V)) (‖x.1‖⁻¹ • x.1)) =ᵐ[ν] D :=
    by
    have hae : ∀ᵐ x : V × S ∂ν, x.1 ≠ 0 :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton (0 : V)).preimage
        measurable_fst).compl).2 ((Measure.ae_ne volume (0 : V)).mono fun z hz =>
          ae_of_all _ fun _ => hz)
    filter_upwards [hae] with x hx
    rcases x with ⟨z, σ⟩
    have hz : 0 < ‖z‖ := norm_pos_iff.mpr hx
    have hσ := norm_eq_of_mem_sphere σ
    have hn : ‖‖z‖ • (σ : V)‖ = ‖z‖ := by rw [norm_smul, norm_norm, hσ, mul_one]
    have hdir : ‖‖z‖ • (σ : V)‖ • (‖z‖⁻¹ • z) = z := by
      rw [hn, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
    have hB : J.B (‖z‖ • (σ : V)) (‖z‖⁻¹ • z) = J.B z σ := by
      unfold CollisionKernel.B
      rw [hn, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        mul_inv_cancel₀ hz.ne', one_mul, real_inner_comm]
    have hpost : postVel (u + ‖z‖ • (σ : V)) u (‖z‖⁻¹ • z) =
        postVel (u + z) u σ := by
      unfold postVel
      rw [add_sub_cancel_left, add_sub_cancel_left]
      have hL : (‖‖z‖ • (σ : V)‖ / 2) • (‖z‖⁻¹ • z) = (1 / 2 : ℝ) • z :=
        by
        rw [show ‖‖z‖ • (σ : V)‖ / 2 = (1 / 2 : ℝ) * ‖‖z‖ • (σ : V)‖ by
          ring,
          ← smul_smul, hdir]
      have hR : (‖z‖ / 2) • (σ : V) = (1 / 2 : ℝ) • (‖z‖ • (σ : V)) := by
        rw [smul_smul]
        congr 1
        ring
      rw [hL, hR, ← smul_add, ← smul_add]
      congr 1
      abel
    dsimp only [A, D]
    rw [hB, hpost]
  have hi' : Integrable (fun x : V × S =>
      A (‖x.1‖ • (x.2 : V)) (‖x.1‖⁻¹ • x.1)) ν := by
    let e (x : V × S) : V × V := (x.1, x.2)
    let T (x : V × S) : V × V := (‖x.1‖ • (x.2 : V), ‖x.1‖⁻¹ • x.1)
    have he : MeasurableEmbedding e :=
      MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet)
    have hT : Measurable T := by unfold T; fun_prop
    have hι : Integrable (Function.uncurry A) (ν.map e) :=
      (he.integrable_map_iff).2 hi
    change Integrable (Function.uncurry A)
      (((volume : Measure V).prod (volume : Measure V).toSphere).map
        (fun x : V × S => (x.1, (x.2 : V)))) at hι
    rw [← PDEResLib.map_prod_toSphere_swap (E := V)] at hι
    exact (integrable_map_measure hι.aestronglyMeasurable hT.aemeasurable).1 hι
  have hiD := hi'.congr heq
  have hD : (∫ x, D x ∂ν) = ∫ x : V × S, A x.1 x.2 ∂ν :=
    (integral_congr_ae heq).symm.trans hswap
  have hs : (∫ x : V × S, A x.1 x.2 + D x ∂ν) =
      2 * ∫ x : V × S, A x.1 x.2 ∂ν := by
    rw [integral_add hi hiD, hD, two_mul]
  have hpoint (x : V × S) : A x.1 x.2 + D x =
      J.B x.1 x.2 * F (postVel (u + x.1) u x.2) *
        (m (u + x.1) + m (u + ‖x.1‖ • (x.2 : V)) - 2 * m (postVel (u + x.1) u x.2)) := by
    dsimp only [A, D]
    ring
  simp_rw [hpoint] at hs
  change (∫ x : V × S, A x.1 x.2 ∂ν) = _
  rw [hs]
  ring

/-- A bounded Schwartz function with bounded Hessian has a clipped
quadratic bound for its symmetric second difference. -/
theorem exists_abs_schwartz_secondDifference_le (f : 𝓢(V, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v z : V,
      |f (v + z) + f (v - z) - 2 * f v| ≤ C * min (‖z‖ ^ 2) 1 := by
  let D := SchwartzMap.fderivCLM ℝ V ℝ f
  let D₂ := SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℝ) D
  let B := SchwartzMap.seminorm ℝ 0 0 D₂
  let A := SchwartzMap.seminorm ℝ 0 0 f
  have hB : 0 ≤ B := apply_nonneg _ _
  have hA : 0 ≤ A := apply_nonneg _ _
  have hb (v : V) : ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ B := by
    have he : (D : V → (V →L[ℝ] ℝ)) = fderiv ℝ f :=
      funext (SchwartzMap.fderivCLM_apply ℝ f)
    rw [← he, ← SchwartzMap.fderivCLM_apply ℝ D]
    exact SchwartzMap.norm_le_seminorm ℝ D₂ v
  have hrem (v z : V) : ‖f (v + z) - f v - fderiv ℝ f v z‖ ≤ ‖z‖ ^ 2 * B := by
    have hs := enorm_sub_sub_fderiv_le_lintegral_fderiv_fderiv (f.smooth 2) v z
    have hb' : (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (v + t •
      z)‖ₑ) ≤
        ENNReal.ofReal B := by
      calc
        _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal B := lintegral_mono fun t => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hb _)
        _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
          sub_zero, ENNReal.ofReal_one, mul_one]
    have hs' := hs.trans (mul_le_mul_right hb' _)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hB)] at hs'
    exact hs'
  refine ⟨max (2 * B) (4 * A), by positivity, fun v z => ?_⟩
  by_cases hz : ‖z‖ ^ 2 ≤ 1
  · rw [min_eq_left hz, ← Real.norm_eq_abs]
    have he : f (v + z) + f (v - z) - 2 * f v =
        (f (v + z) - f v - fderiv ℝ f v z) +
        (f (v + -z) - f v - fderiv ℝ f v (-z)) := by
      rw [map_neg, ← sub_eq_add_neg]
      ring
    rw [he]
    have hm := hrem v (-z)
    rw [norm_neg] at hm
    refine (norm_add_le _ _).trans ((add_le_add (hrem v z) hm).trans ?_)
    rw [show ‖z‖ ^ 2 * B + ‖z‖ ^ 2 * B = 2 * B * ‖z‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hz)), mul_one, ← Real.norm_eq_abs]
    have ha (y : V) : ‖f y‖ ≤ A := SchwartzMap.norm_le_seminorm ℝ f y
    have hh : ‖2 * f v‖ ≤ 2 * A := by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (ha _) (by norm_num)
    refine (norm_sub_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add (ha _) (ha _))) hh).trans ?_)
    rw [show A + A + 2 * A = 4 * A by ring]
    exact le_max_right _ _

/-- The symmetrized Gaussian difference is uniformly quadratic at small
displacements on the time slab. -/
theorem exists_abs_muKappa_secondDifference_le {ρ κ T : ℝ}
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 ≤ ρ - κ * T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ v z : V,
      |muKappa ρ κ t (v + z) + muKappa ρ κ t (v - z) - 2 * muKappa ρ κ t v| ≤
        C * min (‖z‖ ^ 2) 1 := by
  let F := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let c := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hρ : 0 ≤ ρ := (mul_nonneg hκ hT₀).trans (sub_nonneg.mp hT)
  obtain ⟨D, hD, hdiff⟩ := exists_abs_schwartz_secondDifference_le F
  refine ⟨c⁻¹ * D * max (2 * ρ) 1, by positivity, fun t ht v z => ?_⟩
  let b := ρ - κ * t
  let r := Real.sqrt (2 * b)
  have hb : 0 ≤ b := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2 hκ).trans
    (sub_nonneg.mp hT))
  have hbρ : b ≤ ρ := sub_le_self _ (mul_nonneg hκ ht.1)
  let k := Real.exp (-b) / c
  have hk : 0 ≤ k := div_nonneg (Real.exp_nonneg _) hc.le
  have hk' : k ≤ c⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)) hc.le
  have he (x : V) : muKappa ρ κ t x = k * F (r • x) := by
    simp only [F, stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one, stdMaxwellian_def,
      Nat.cast_ofNat, k, muKappa]
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne', ← Real.exp_add, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
    congr 1
    dsimp only [b]
    ring
  have hclip : min (‖r • z‖ ^ 2) 1 ≤ max (2 * ρ) 1 * min (‖z‖ ^ 2) 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
    by_cases hz : ‖z‖ ^ 2 ≤ 1
    · rw [min_eq_left hz]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hbρ (by norm_num)).trans (le_max_left _ _)) (sq_nonneg _))
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hz)), mul_one]
      exact (min_le_right _ _).trans (le_max_right _ _)
  rw [he, he, he, smul_add, smul_sub, show k * F (r • v + r • z) +
      k * F (r • v - r • z) - 2 * (k * F (r • v)) =
      k * (F (r • v + r • z) + F (r • v - r • z) - 2 * F (r • v)) by ring,
    abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ k * (D * min (‖r • z‖ ^ 2) 1) :=
      mul_le_mul_of_nonneg_left (hdiff (r • v) (r • z)) hk
    _ ≤ c⁻¹ * (D * (max (2 * ρ) 1 * min (‖z‖ ^ 2) 1)) :=
      mul_le_mul hk' (mul_le_mul_of_nonneg_left hclip hD) (by positivity) (by positivity)
    _ = _ := by ring

/-- The first term in the comparison is bounded after angular cancellation.
Only its outgoing background remains in the clipped moment. -/
theorem exists_enorm_integral_gaussian_midpointIncrement_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ ε > 0, ∀ u : V, ∀ {f : V → ℝ},
      Continuous f →
      let J := K.angularTruncation ε
      let m := muKappa ρ κ t
      let p (x : V × S) := postVel (u + x.1) u x.2
      let F (x : V × S) := J.B x.1 x.2 * (m (p x) * f (p x)) * (m (u + x.1) - m (p x))
      Integrable F (volume.prod (sphereMeasure 3)) →
      ‖∫ x : V × S, F x ∂(volume.prod (sphereMeasure 3))‖ₑ ≤
        C * ENNReal.ofReal (bracket u ^ (γ + 2 * s)) * eLpNorm f 2 (volume : Measure V) := by
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_clipped_gaussian_background_slice_le
    hB hK.forward_supported hK.s_pos.le hK.s_lt_one hβ hT
  obtain ⟨D, hD, hsmall⟩ := exists_abs_muKappa_secondDifference_le hκ hT₀ hT.le
  refine ⟨ENNReal.ofReal (D / 2) * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA, ?_⟩
  intro t ht ε hε u f hf J m p F hi
  let ν : Measure (V × S) := volume.prod (sphereMeasure 3)
  let Q (x : V × S) := J.B x.1 x.2 * (m (p x) * f (p x)) *
    (m (u + x.1) + m (u + ‖x.1‖ • (x.2 : V)) - 2 * m (p x))
  have he : (∫ x : V × S, F x ∂ν) = (1 / 2 : ℝ) * ∫ x : V × S, Q x ∂ν :=
    integral_postVel_increment_eq_half_secondDifference J u m (fun v => m v * f v) hi
  have hpart (x : V × S) : p x =
      (1 / 2 : ℝ) • ((u + x.1) + (u + ‖x.1‖ • (x.2 : V))) := by
    dsimp only [p, postVel]
    simp only [add_sub_cancel_left, smul_add, smul_smul]
    rw [show ‖x.1‖ / 2 = (1 / 2 : ℝ) * ‖x.1‖ by ring]
    abel
  have hμ (v : V) : m v ≤ Real.exp (-((ρ - κ * T) * ‖v‖ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hle : ρ - κ * T ≤ ρ - κ * t :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ
    exact neg_le_neg ((mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (hT.le.trans hle)))
  let U (x : V × S) :=
    ENNReal.ofReal (K.B x.1 x.2 * min (‖p x - (u + x.1)‖ ^ 2) 1 *
      Real.exp (-((ρ - κ * T) * ‖p x‖ ^ 2)) * |f (p x)|)
  have hU : Measurable U := by
    have hkin₀ : Measurable (fun x : V × S => K.kin ‖x.1‖) := by
      simp_rw [hkin _ (norm_nonneg _)]
      fun_prop
    have hAng : Measurable (fun x : V × S => K.ang (⟪x.1, (x.2 : V)⟫ / ‖x.1‖)) :=
      hK.measurable_angular.comp (by fun_prop)
    have hp : Continuous p := by unfold p postVel; fun_prop
    unfold U CollisionKernel.B
    fun_prop
  have hQ (x : V × S) : ‖Q x‖ₑ ≤ ENNReal.ofReal D * U x := by
    let z := u + x.1 - p x
    have h₁ : p x + z = u + x.1 := by dsimp only [z]; abel
    have h₂ : p x - z = u + ‖x.1‖ • (x.2 : V) := by
      have hmid := hpart x
      have he₂ := congrArg ((2 : ℝ) • ·) hmid
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at he₂
      dsimp only [z]
      calc
        _ = (2 : ℝ) • p x - (u + x.1) := by rw [two_smul]; abel
        _ = _ := by rw [he₂]; abel
    have hd := hsmall t ht (p x) z
    rw [h₁, h₂, show ‖z‖ = ‖p x - (u + x.1)‖ from norm_sub_rev _ _] at hd
    have hBJ : J.B x.1 x.2 ≤ K.B x.1 x.2 :=
      mul_le_mul_of_nonneg_left (K.angularTruncation_ang_le ε _) (K.kin_nonneg _)
    let E := Real.exp (-((ρ - κ * T) * ‖p x‖ ^ 2))
    have hE : 0 ≤ E := Real.exp_nonneg _
    have hm : 0 ≤ m (p x) := (muKappa_pos ρ κ t _).le
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul hD]
    simp only [Q, abs_mul, abs_of_nonneg (J.B_nonneg _ _), abs_of_nonneg hm]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul (mul_le_mul hBJ (mul_le_mul_of_nonneg_right (hμ (p x))
        (abs_nonneg _)) (mul_nonneg hm (abs_nonneg _)) (K.B_nonneg _ _))
      hd (abs_nonneg _) (mul_nonneg (K.B_nonneg _ _) (mul_nonneg hE (abs_nonneg _)))).trans_eq ?_
    ring
  have hUbound : (∫⁻ x, U x ∂ν) ≤
      A * ENNReal.ofReal (bracket u ^ (γ + 2 * s)) * eLpNorm f 2 (volume : Measure V) := by
    rw [lintegral_prod _ hU.aemeasurable]
    let V₀ (v : V) := ∫⁻ σ : S, ENNReal.ofReal (K.B (v - u) σ *
      min (‖postVel v u σ - v‖ ^ 2) 1 *
        Real.exp (-((ρ - κ * T) * ‖postVel v u σ‖ ^ 2)) * |f (postVel v u σ)|)
          ∂sphereMeasure 3
    have hEq (z : V) : (∫⁻ σ : S, U (z, σ) ∂sphereMeasure 3) = V₀ (u + z) := by
      simp only [U, V₀, p, add_sub_cancel_left]
    simp_rw [hEq]
    rw [lintegral_add_left_eq_self]
    have hEq' (v : V) (σ : S) : K.B (v - u) σ * min (‖postVel v u σ - v‖ ^ 2) 1 *
        Real.exp (-((ρ - κ * T) * ‖postVel v u σ‖ ^ 2)) * |f (postVel v u σ)| =
          K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) * min (‖postVel v u σ - v‖ ^ 2) 1 *
            ‖v - u‖ ^ γ * Real.exp (-((ρ - κ * T) * ‖postVel v u σ‖ ^ 2)) *
              |f (postVel v u σ)| := by
      rw [CollisionKernel.B, hkin _ (norm_nonneg _)]
      ring
    simp_rw [V₀, hEq']
    exact hbound true true u hf
  rw [he, enorm_mul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hi' : ‖∫ x, Q x ∂ν‖ₑ ≤ ENNReal.ofReal D *
      (A * ENNReal.ofReal (bracket u ^ (γ + 2 * s)) * eLpNorm f 2 (volume : Measure V)) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hQ).trans ?_)
    rw [lintegral_const_mul _ hU]
    exact mul_le_mul_right hUbound _
  refine (mul_le_mul_right hi' _).trans_eq ?_
  rw [show D / 2 = (1 / 2 : ℝ) * D by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ac_rfl

end KineticTheory.Boltzmann.AMUXY.ARMA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.RoughSobolevCoercivity
import PDEResearchLib.Toolkit.MeasureTheory.L2ProductConvergence

/-! # AMSY (3.14) on the weighted Sobolev domain -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f
v) q volume)`. -/
local notation "n[" p "," q "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume)

/-- If `g` is measurable and `N[w,1,g] ≠ ⊤`, then `fun v => bracket v ^ w * |g v|` is integrable.
-/
private theorem integrable_weighted_abs_of_norm_ne_top {w : ℝ} {g : V → ℝ}
    (hg : Measurable g) (hfin : N[w,1,g] ≠ ⊤) :
    Integrable (fun v => bracket v ^ w * |g v|) := by
  have hm : Measurable (fun v : V => bracket v ^ w * g v) :=
    (continuous_bracket_rpow _).measurable.mul hg
  have hi := memLp_one_iff_integrable.mp ⟨hm.aestronglyMeasurable, hfin.lt_top⟩
  simpa only [abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)] using hi.abs

/-- If `g` is measurable and `N[w,1,g] ≠ ⊤`, then `n[w,1,g]` is the integral `∫ v, bracket v ^ w *
|g v|`. -/
private theorem norm_weighted_one_eq_integral_of_norm_ne_top {w : ℝ} {g : V → ℝ}
    (hg : Measurable g) (hfin : N[w,1,g] ≠ ⊤) :
    n[w,1,g] = ∫ v, bracket v ^ w * |g v| := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)]
  have hpos (v : V) : 0 ≤ bracket v ^ w * |g v| :=
    mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_weighted_abs_of_norm_ne_top hg hfin)
    (ae_of_all _ hpos), ENNReal.toReal_ofReal (integral_nonneg hpos)]

set_option maxHeartbeats 800000 in
/-- AMSY (3.14) in the equivalent Gagliardo seminorm of the weighted test.
The angular-cutoff limit is interpreted in the extended reals. -/
theorem exists_extendedWeightedSelfCollision_coercive_fracDiff_quantitative
    {K : CollisionKernel 3} {s γ k a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hk₁ : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ δ : ℝ≥0∞, ∃ α β D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < α ∧ 0 < β ∧ 0 < D ∧
      α = angularCosineLoss K 2 / 8 ∧
      ∀ {g f : V → ℝ}, Measurable g → Measurable f → N[3 + γ + 2 * s,1,g] ≤ δ →
        N[k + γ / 2,2,g] ≠ ⊤ → N[k + γ / 2,2,f] ≠ ⊤ →
        let F (v : V) := stdMaxwellian 3 v + g v
        (∀ v, 0 ≤ F v) →
        let w (v : V) := bracket v ^ (k + γ / 2) * f v
        fracDiffENorm volume univ 2 s w ≠ ⊤ →
        extendedWeightedSelfCollision K γ k F f ≤ Real.toEReal
          ((partnerAngularMoment K γ k).toReal * n[γ,1,f] *
            n[k + γ / 2,2,g] * n[k + γ / 2,2,f] +
          D * (n[k,2,f] ^ 2 + n[1 + γ,1,f] * n[k,2,g] * n[k,2,f]) -
          α * n[k + γ / 2,2,f] ^ 2 - β * (fracDiffENorm volume univ 2 s w).toReal ^ 2) := by
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hM (v : V) : M v = stdMaxwellian 3 v := by
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hk₀ : 0 < k := by linarith
  have hlo := angular_lower_mul_sin K ha.2 hc.le (fun θ hθ => (hang θ hθ).1)
  simp only [Nat.reduceSub, pow_one] at hlo
  obtain ⟨L, hL, hLoss⟩ :=
    exists_pos_le_angularCosineLoss hK hfwd hs ha.1 (by positivity : 0 < 2 / Real.pi * c) hlo
  have hLoss₂ : 0 < angularCosineLoss K 2 := hL.trans_le (hLoss 2 (by norm_num))
  let A := angularCosineLoss K 2 / 8
  have hA : 0 < A := by unfold A; positivity
  let J₀ := angularCosineLoss K 2 / 2 *
    ((∫ w : V, bracket w ^ γ * stdMaxwellian 3 w) + 1 / 2)
  have hJ₀ : 0 ≤ J₀ := by
    have hm : 0 ≤ ∫ w : V, bracket w ^ γ * stdMaxwellian 3 w :=
      integral_nonneg fun w =>
        mul_nonneg (bracket_rpow_nonneg w γ) (stdMaxwellian_pos w).le
    unfold J₀
    positivity
  obtain ⟨R, hR, hReg⟩ := exists_regular_weighted_self_bounds_of_measurable
    hK hfwd hk hkin hs hγ.le hγ₁ (by linarith : 9 / 2 ≤ k) (by positivity : 0 < A / 4) M
  obtain ⟨D, δ₀, hD, hδ₀, hSob⟩ :=
    exists_weighted_fracDiff_sq_le_collisionDifferenceEnergyWith_add hK hs₀ hs hfwd hk hkin
      hγ.le (by linarith) ha hc hC hang
  let J := ENNReal.ofReal ((Real.sqrt (1 / 2)) ^ (-γ - 3)) * commutatorAngularMoment K 2
  let B₀ := 2 * (k / 8 * Real.pi) ^ 2 * J.toReal * (n[γ,1,M] + 1)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  let ρ := min (1 / 16 : ℝ) (A / (4 * (1 + B₀)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ₁ : ρ ≤ 1 / 16 := min_le_left _ _
  have hρB : ρ * B₀ ≤ A / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (1 + B₀))).mp
      (min_le_right (1 / 16 : ℝ) (A / (4 * (1 + B₀))))
    nlinarith only [h, hρ.le]
  let η := ρ / (4 * k)
  have hη : 0 < η := by positivity
  let d := k * (1 / η + 5) * J.toReal
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let L₀ := k * (4 / η + 9) * J.toReal * n[6 + γ,1,M]
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  obtain ⟨L, hL, hMild⟩ : ∃ L ≥ 0, ∀ {F u : V → ℝ}, Measurable F → Measurable u →
      N[2 + γ,1,F] ≠ ⊤ → N[γ / 2,2,u] ≠ ⊤ → n[2 + γ,1,F] ≤ n[2 + γ,1,M] + 1 →
      s < 1 / 2 →
      k * |∫ x, oddCommutatorIntegrandOnFunctions (commutatorCosine k) F u u x
        ∂K.collisionMeasure| ≤ L * n[0,2,u] ^ 2 := by
    by_cases hm : s < 1 / 2
    · obtain ⟨T, hT, ht⟩ := exists_integrable_mild_odd_diagonal_commutatorOnFunctions
        hK hfwd hk hkin hγ.le hγ₁ hm
      refine ⟨k * T.toReal * (n[2 + γ,1,M] + 1), by positivity, ?_⟩
      intro F u hF hu hFfin huW hSmall _
      have hU := ne_top_of_le_ne_top huW (weightedNorm_mono (by linarith : 0 ≤ γ / 2) 2 u)
      simp only [Real.rpow_zero, one_mul] at hU ⊢
      have hh := (ht (measurable_commutatorCosine k) (abs_commutatorCosine_le_one hk₀.le)
        hF hu hFfin huW).2
      have hr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top hT (ENNReal.pow_ne_top hU)) hFfin) hh
      simp only [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_pow] at hr
      have hle := mul_le_mul_of_nonneg_left hSmall
        (show 0 ≤ T.toReal * (eLpNorm u 2 volume).toReal ^ 2 by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left (hr.trans hle) hk₀.le]
    · exact ⟨0, le_rfl, fun _ _ _ _ _ h => (hm h).elim⟩
  let δ := min (min (min 1 δ₀) (ENNReal.ofReal (1 / 2))) (ENNReal.ofReal (A / (16 * (1 + d))))
  have hδ : 0 < δ := lt_min (lt_min (lt_min zero_lt_one hδ₀)
    (ENNReal.ofReal_pos.mpr (by norm_num))) (ENNReal.ofReal_pos.mpr (by positivity))
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  let β := min (ρ / (4 * (1 + D.toReal))) (A / (8 * (1 + D.toReal)))
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  have hβD₁ : β * D.toReal ≤ ρ / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (1 + D.toReal))).mp
      (min_le_left (ρ / (4 * (1 + D.toReal))) (A / (8 * (1 + D.toReal))))
    nlinarith only [h, hβ.le]
  have hβD₂ : β * D.toReal ≤ A / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (1 + D.toReal))).mp
      (min_le_right (ρ / (4 * (1 + D.toReal))) (A / (8 * (1 + D.toReal))))
    nlinarith only [h, hβ.le]
  refine ⟨δ, A, β, R + L₀ + L + J₀, hδ, hδ₁, hA, hβ, by positivity, rfl, ?_⟩
  intro g f hg hf hgs hgW hfW F hF₀ w hwf
  let u (v : V) := bracket v ^ k * f v
  by_cases hE : collisionDifferenceEnergyWith K F u = ⊤
  · change collisionDifferenceEnergyWith K F (fun v => bracket v ^ k * f v) = ⊤ at hE
    rw [extendedWeightedSelfCollision, if_pos hE]
    exact bot_le
  have hF : Measurable F := continuous_maxwellian.measurable.add hg
  have hu : Measurable u := (continuous_bracket_rpow _).measurable.mul hf
  have hWu (v : V) : bracket v ^ (γ / 2) * u v = w v := by
    dsimp [u, w]
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_comm]
  have huW : N[γ / 2,2,u] ≠ ⊤ := by simpa only [hWu] using hfW
  have hw₂ : MemLp w 2 volume :=
    ⟨((continuous_bracket_rpow _).measurable.mul hf).aestronglyMeasurable, hfW.lt_top⟩
  let U := n[k,2,f]
  let W := n[k + γ / 2,2,f]
  let E := (collisionDifferenceEnergyWith K F u).toReal
  let H := (fracDiffENorm volume univ 2 s w).toReal
  have hU : n[0,2,u] = U := by simp only [u, U, Real.rpow_zero, one_mul]
  have hW : n[γ / 2,2,u] = W := by simp only [hWu, w, W]
  have hgm {p : ℝ} (hp : p ≤ 3 + γ + 2 * s) : N[p,1,g] ≤ N[3 + γ + 2 * s,1,g] :=
    weightedNorm_mono hp 1 g
  have hgmfin : N[3 + γ + 2 * s,1,g] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hgs.trans hδ₁)
  have hgfin {p : ℝ} (hp : p ≤ 3 + γ + 2 * s) : N[p,1,g] ≠ ⊤ :=
    ne_top_of_le_ne_top hgmfin (hgm hp)
  have hg₁ {p : ℝ} (hp : p ≤ 3 + γ + 2 * s) : n[p,1,g] ≤ 1 := by
    simpa using (ENNReal.toReal_mono ENNReal.one_ne_top ((hgm hp).trans (hgs.trans hδ₁)))
  have hΦ : (M : V → ℝ) + g = F := by
    funext v
    change M v + g v = stdMaxwellian 3 v + g v
    rw [hM]
  have hFm {p : ℝ} (hp : p ≤ 3 + γ + 2 * s) : N[p,1,F] ≠ ⊤ := by
    let A (v : V) := bracket v ^ p * M v
    let B (v : V) := bracket v ^ p * g v
    have he : (fun v => bracket v ^ p * F v) = A + B := by
      rw [← hΦ]
      ext v
      simp only [Pi.add_apply, mul_add, A, B]
    rw [he]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨weightedSchwartz_eLpNorm_ne_top _ _ M, hgfin hp⟩)
      (eLpNorm_add_le ((continuous_bracket_rpow _).measurable.mul
        M.continuous.measurable).aestronglyMeasurable
        ((continuous_bracket_rpow _).measurable.mul hg).aestronglyMeasurable le_rfl)
  have hF₁ {p : ℝ} (hp : p ≤ 3 + γ + 2 * s) : n[p,1,F] ≤ n[p,1,M] + 1 := by
    rw [← hΦ]
    exact (norm_weighted_add_le_of_measurable p le_rfl M.continuous.measurable hg
      (weightedSchwartz_eLpNorm_ne_top _ _ M) (hgfin hp)).trans
      (add_le_add_right (hg₁ hp) _)
  have hγm : γ ≤ 3 + γ + 2 * s := by linarith
  have h₂m : 2 + γ ≤ 3 + γ + 2 * s := by linarith
  have hF₂i : Integrable (fun v => bracket v ^ (2 + γ) * F v) := by
    simpa only [abs_of_nonneg (hF₀ _)] using integrable_weighted_abs_of_norm_ne_top hF (hFm h₂m)
  have hwEq (v : V) : bracket v ^ γ * u v ^ 2 = w v ^ 2 := by
    rw [← hWu, mul_pow (bracket v ^ (γ / 2)) _, ← Real.rpow_two (bracket v ^ (γ / 2)),
      ← Real.rpow_mul (bracket_pos v).le, div_mul_cancel₀ _ (by norm_num)]
  have hui : Integrable (fun v => bracket v ^ γ * u v ^ 2) := by
    simpa only [hwEq] using (memLp_two_iff_integrable_sq hw₂.aestronglyMeasurable).mp hw₂
  have hWsq : (∫ v, bracket v ^ γ * u v ^ 2) = W ^ 2 := by
    simp_rw [hwEq]
    rw [show W = (eLpNorm w 2 volume).toReal from rfl,
      L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hw₂]
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Real.sq_sqrt (integral_nonneg fun v => sq_nonneg (w v))).symm
  have hgγ : (∫ v, bracket v ^ γ * |g v|) ≤ 1 / 2 := by
    rw [← norm_weighted_one_eq_integral_of_norm_ne_top hg (hgfin hγm)]
    have h := (hgm hγm).trans (hgs.trans ((min_le_left _ _).trans (min_le_right _ _)))
    simpa only [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hUsq : (∫ v, u v ^ 2) = U ^ 2 := by
    have hweight : N[k,2,f] ≠ ⊤ :=
      ne_top_of_le_ne_top hfW (weightedNorm_mono (by linarith : k ≤ k + γ / 2) 2 f)
    have hu₂ : MemLp u 2 volume := ⟨hu.aestronglyMeasurable, hweight.lt_top⟩
    rw [show U = (eLpNorm u 2 volume).toReal from rfl,
      L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hu₂]
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Real.sq_sqrt (integral_nonneg fun v => sq_nonneg (u v))).symm
  let I := ∫ y : V, F y * ∫ v : V, ‖v - y‖ ^ γ * u v ^ 2
  have hI₀ : 0 ≤ I := integral_nonneg fun y =>
    mul_nonneg (hF₀ y) (integral_nonneg fun _ => by positivity)
  have hI := kinetic_perturbation_sq_ge_half_weight_sub hγ.le hγ₁ hg hu
    (integrable_weighted_abs_of_norm_ne_top hg (hgfin hγm)) hui hgγ hF₀
  rw [hWsq, hUsq] at hI
  have hmA : angularCosineLoss K 2 ≤ angularCosineLoss K (2 * k - 3 - γ) := by
    rw [angularCosineLoss_eq_angularWeightDissipation hK.measurable_ang hfwd (by norm_num),
      angularCosineLoss_eq_angularWeightDissipation hK.measurable_ang hfwd (by linarith)]
    exact mul_le_mul_of_nonneg_left
      (angularWeightDissipation_mono hK hs (by norm_num) (by linarith)) (by positivity)
  have hMbound : -(angularCosineLoss K (2 * k - 3 - γ) / 2) * I ≤
      -(2 * A) * W ^ 2 + J₀ * U ^ 2 := by
    calc
      _ ≤ -(angularCosineLoss K 2 / 2) * I :=
        mul_le_mul_of_nonneg_right (by linarith) hI₀
      _ ≤ _ := by
        have h := mul_le_mul_of_nonpos_left hI
          (show -(angularCosineLoss K 2 / 2) ≤ 0 by linarith)
        exact h.trans_eq (by unfold A J₀; ring)
  have hSb : (∫⁻ v : V, ENNReal.ofReal
        (bracket v ^ max 2 (2 * s + γ) * |F v - stdMaxwellian 3 v|)) ≤ δ₀ := by
    have he (v : V) : F v - stdMaxwellian 3 v = g v := by dsimp [F]; ring
    simp only [he]
    have h := (hgm (p := max 2 (2 * s + γ)) (max_le (by linarith) (by linarith))).trans
      (hgs.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    simpa only [eLpNorm_one_eq_lintegral_enorm, ← ofReal_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (bracket_rpow_nonneg _ _)] using h
  have hS := hSob hF hF₀ hSb hF₂i hu (by simpa only [hWu] using hw₂)
    (by simpa only [hWu] using hwf)
  have hSreal : H ^ 2 ≤ D.toReal * (E + W ^ 2) := by
    simp only [hWu] at hS
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hD
      (ENNReal.add_ne_top.mpr ⟨hE, ENNReal.pow_ne_top hfW⟩)) hS
    simpa only [hWu, ENNReal.toReal_pow, ENNReal.toReal_mul,
      ENNReal.toReal_add hE (ENNReal.pow_ne_top hfW), H, E, W, w] using h
  have hSbound : β * H ^ 2 ≤ ρ / 4 * E + A / 8 * W ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hSreal hβ.le
    nlinarith only [h, mul_le_mul_of_nonneg_right hβD₁ (show 0 ≤ E from ENNReal.toReal_nonneg),
      mul_le_mul_of_nonneg_right hβD₂ (sq_nonneg W)]
  obtain ⟨_, _, hReg₀, _⟩ :=
    hReg hg hf (hgfin h₂m) hgW hfW (hg₁ h₂m)
  rw [hΦ] at hReg₀
  let Q := ∫ x, cosineCollisionSquare k F u x ∂K.collisionMeasure
  let O := ∫ x, oddCommutatorIntegrandOnFunctions (commutatorCosine k) F u u x ∂K.collisionMeasure
  let P := (partnerAngularMoment K γ k).toReal * n[γ,1,f] *
    n[k + γ / 2,2,g] * W
  let T := n[1 + γ,1,f] * n[k,2,g] * U
  have hQ₀ : 0 ≤ Q := integral_nonneg fun _ => mul_nonneg (hF₀ _) (sq_nonneg _)
  have hE₀ : 0 ≤ E := ENNReal.toReal_nonneg
  have hDint : Integrable (fun x : (V × V) × sphere (0 : V) 1 =>
      F x.1.2 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) ^ 2) K.collisionMeasure := by
    have hm : Measurable (fun x : (V × V) × sphere (0 : V) 1 =>
        F x.1.2 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) ^ 2) := by fun_prop
    refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hF₀ _) (sq_nonneg _))]
    exact lt_top_iff_ne_top.mpr hE
  have hDreal :
      (∫ x : (V × V) × sphere (0 : V) 1,
        F x.1.2 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) ^ 2 ∂K.collisionMeasure) = E := by
    have hnon (x : (V × V) × sphere (0 : V) 1) :
        0 ≤ F x.1.2 * (u (postVel x.1.1 x.1.2 x.2) - u x.1.1) ^ 2 :=
      mul_nonneg (hF₀ _) (sq_nonneg _)
    unfold E collisionDifferenceEnergyWith
    rw [← ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ hnon),
      ENNReal.toReal_ofReal (integral_nonneg hnon)]
  obtain ⟨N, _, hN, hReverse⟩ := integral_collisionDifference_sq_le_cosineCollisionSquare
    hK hfwd hk hkin hγ.le hs (by linarith : 1 ≤ k) hF hF₀ hu (hFm hγm) huW
  have hQi := integrable_cosineCollisionSquare_of_energy hK hfwd hk hkin hγ.le hs
    (by linarith : 1 ≤ k) hF hF₀ hu (hFm hγm) huW hE
  have hDle := hReverse (ν := K.collisionMeasure) le_rfl hDint hQi
  rw [hDreal] at hDle
  change E ≤ 2 * Q + N at hDle
  have hNle : N ≤ B₀ * W ^ 2 := by
    rw [hW] at hN
    change N ≤ 2 * (k / 8 * Real.pi) ^ 2 * (J.toReal * W ^ 2 * n[γ,1,F]) at hN
    have h := mul_le_mul_of_nonneg_left (hF₁ hγm)
      (show 0 ≤ 2 * (k / 8 * Real.pi) ^ 2 * J.toReal * W ^ 2 by positivity)
    dsimp only [B₀]
    nlinarith only [hN, h]
  have hQbound : -Q / 2 ≤ -ρ * E + A / 4 * W ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (hDle.trans (add_le_add_right hNle _)) hρ.le
    nlinarith only [h, mul_le_mul_of_nonneg_right hρ₁ hQ₀,
      mul_le_mul_of_nonneg_right hρB (sq_nonneg W), hQ₀]
  have hObound : k * O ≤ ρ / 4 * E + (L₀ + L) * U ^ 2 + A / 16 * W ^ 2 := by
    by_cases hm : s < 1 / 2
    · have h' := hMild hF hu (hFm h₂m) huW (hF₁ h₂m) hm
      rw [hU] at h'
      nlinarith only [h', mul_le_mul_of_nonneg_left (le_abs_self O) hk₀.le,
        mul_nonneg hρ.le hE₀, mul_nonneg hL₀ (sq_nonneg U), mul_nonneg hA.le (sq_nonneg W)]
    · have hh := abs_integral_odd_diagonal_commutatorOnFunctions_le hK (le_of_not_gt hm) hs
        hfwd hk hkin hγ.le hγ₁ (abs_commutatorCosine_le_one hk₀.le) hF hu
        M.continuous.measurable hg hF₀ (fun v => by rw [hM]; exact (stdMaxwellian_pos v).le)
        (fun v => by rw [hM]; exact add_le_add_right (le_abs_self (g v)) _)
        (weightedSchwartz_eLpNorm_ne_top _ _ M) hgmfin huW hE hη
      dsimp only at hh
      rw [hU, hW] at hh
      have hηk : k * η = ρ / 4 := by dsimp [η]; field_simp
      have hb : n[3 + γ + 2 * s,1,g] ≤ A / (16 * (1 + d)) := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgs.trans (min_le_right _ _))
        rw [ENNReal.toReal_ofReal (by positivity)] at h
        exact h
      have hdg : d * n[3 + γ + 2 * s,1,g] ≤ A / 16 := by
        have h := (le_div_iff₀ (by positivity : 0 < 16 * (1 + d))).mp hb
        nlinarith only [h, ENNReal.toReal_nonneg (a := N[3 + γ + 2 * s,1,g])]
      have ht := mul_le_mul_of_nonneg_left hh hk₀.le
      change k * |O| ≤ k * (η * E + (4 / η + 9) * (J.toReal * U ^ 2 * n[6 + γ,1,M]) +
        (1 / η + 5) * (J.toReal * W ^ 2 * n[3 + γ + 2 * s,1,g])) at ht
      have h := mul_le_mul_of_nonneg_right hdg (sq_nonneg W)
      dsimp only [L₀, d] at h ⊢
      rw [mul_add, mul_add, ← mul_assoc, hηk] at ht
      nlinarith only [ht, h, mul_le_mul_of_nonneg_left (le_abs_self O) hk₀.le,
        mul_nonneg hL (sq_nonneg U)]
  change collisionDifferenceEnergyWith K F (fun v => bracket v ^ k * f v) ≠ ⊤ at hE
  rw [extendedWeightedSelfCollision, if_neg hE, EReal.coe_le_coe_iff]
  change -(angularCosineLoss K (2 * k - 3 - γ) / 2) *
      (∫ y : V, F y * ∫ v : V, ‖v - y‖ ^ γ * u v ^ 2) - Q / 2 +
      (∫ x, regularCosineCommutatorIntegrand k F f u x ∂K.collisionMeasure) + k * O ≤
    P + (R + L₀ + L + J₀) * (U ^ 2 + T) - A * W ^ 2 - β * H ^ 2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  nlinarith only [hMbound, hQbound, hObound, hSbound, (le_abs_self _).trans hReg₀,
    mul_nonneg hρ.le hE₀, mul_nonneg hA.le (sq_nonneg W),
    mul_nonneg (add_nonneg (add_nonneg hL₀ hL) hJ₀) hT]

/-- The squared weighted Bessel potential norm is controlled by the sum of the squared $L^2$ and
fractional-difference seminorms of the weighted function. -/
theorem weightedBessel_norm_sq_le_fracDiff {s b : ℝ} (hs₀ : 0 < s) (hs : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : V → ℝ}, MemLp w 2 volume →
      ∀ H : WeightedBesselPotentialSpace V ℂ s b 2,
        (BesselPotentialSpace.toL2 ℂ hs₀.le H.toBessel : V → ℂ) =ᵐ[volume]
          (fun v => (w v : ℂ)) →
        fracDiffENorm volume univ 2 s w ≠ ⊤ ∧
        ‖H‖ ^ 2 ≤ C * ((eLpNorm w 2 volume).toReal ^ 2 +
          (fracDiffENorm volume univ 2 s w).toReal ^ 2) := by
  let A := fracFourierConst (Module.finrank ℝ V) s
  have hA : 0 < A := fracFourierConst_pos (by simp [Vel]) _
  have hAt : A ≠ ⊤ := fracFourierConst_ne_top _ hs₀ hs
  let D := ENNReal.ofReal (2 ^ s) * (1 + A⁻¹)
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hA.ne'⟩)
  have hD₀ : D ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (zero_lt_one.trans_le le_self_add).ne'
  refine ⟨D.toReal, ENNReal.toReal_pos hD₀ hDt, ?_⟩
  intro w hw H hrep
  let L := BesselPotentialSpace.toL2 ℂ hs₀.le H.toBessel
  have he : eLpNorm (fun v => (w v : ℂ)) 2 volume = eLpNorm w 2 volume :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun _ => Complex.norm_real _)
  have hCplx : MemLp (fun v => (w v : ℂ)) 2 volume :=
    ⟨(Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable),
      he ▸ hw.eLpNorm_lt_top⟩
  have hLp : hCplx.toLp _ = L :=
    Lp.ext ((MemLp.coeFn_toLp hCplx).trans hrep.symm)
  have hDist : (hCplx.toLp _ : 𝓢'(V, ℂ)) = H.toBessel.toDistribution := by
    rw [hLp, BesselPotentialSpace.coe_toL2]
  have hEq : fracDiffENorm volume univ 2 s (fun v => (w v : ℂ)) =
      fracDiffENorm volume univ 2 s w := by
    apply fracDiffENorm_congr_norm
    intro x y
    rw [← Complex.ofReal_sub, Complex.norm_real]
  have hF := fracDiffENorm_two_sq_eq hCplx s
  rw [hEq, hDist] at hF
  have hS := BesselPotentialSpace.homogeneousSobolevENorm_le_enorm hs₀.le le_rfl H.toBessel
  have hsfin := ne_top_of_le_ne_top enorm_ne_top hS
  have hfrac : fracDiffENorm volume univ 2 s w ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0)] at hF
    exact ENNReal.mul_ne_top hAt (ENNReal.pow_ne_top hsfin) hF.symm
  have hZ : homogeneousSobolevENorm 0 H.toBessel.toDistribution = eLpNorm w 2 volume := by
    rw [← hDist, homogeneousSobolevENorm_zero_lp, Lp.enorm_def, eLpNorm_congr_ae
      (MemLp.coeFn_toLp hCplx), he]
  have hS' : homogeneousSobolevENorm s H.toBessel.toDistribution ^ 2 =
      A⁻¹ * fracDiffENorm volume univ 2 s w ^ 2 := by
    rw [hF, ← mul_assoc, ENNReal.inv_mul_cancel hA.ne' hAt, one_mul]
  have h := BesselPotentialSpace.enorm_sq_le hs₀.le H.toBessel
  rw [hZ, hS', ← WeightedBesselPotentialSpace.enorm_def] at h
  have hle : ‖H‖ₑ ^ 2 ≤ D * (eLpNorm w 2 volume ^ 2 + fracDiffENorm volume univ 2 s w ^ 2) := by
    unfold D
    rw [mul_assoc]
    refine h.trans (mul_le_mul_right ?_ _)
    rw [add_mul, one_mul]
    exact add_le_add le_self_add (mul_le_mul_right le_add_self _)
  refine ⟨hfrac, ?_⟩
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hDt (ENNReal.add_ne_top.mpr
    ⟨ENNReal.pow_ne_top hw.eLpNorm_ne_top, ENNReal.pow_ne_top hfrac⟩)) hle
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.pow_ne_top hw.eLpNorm_ne_top)
    (ENNReal.pow_ne_top hfrac), ENNReal.toReal_pow, toReal_enorm] using h'

/-- Approximate a nonnegative full density by nonnegative Schwartz
functions in the weighted Bessel potential norm used by the continuous form. -/
theorem exists_nonneg_schwartz_weightedBessel_sub_lt {s w ε : ℝ}
    (hs₀ : 0 < s) (hs : s < 1) (hε : 0 < ε) {F : V → ℝ} (hF : ∀ v, 0 ≤ F v)
    (h₂ : MemLp (fun v => bracket v ^ w * F v) 2 volume)
    (H : WeightedBesselPotentialSpace V ℂ s w 2)
    (hrep : (BesselPotentialSpace.toL2 ℂ hs₀.le H.toBessel : V → ℂ) =ᵐ[volume]
      (fun v => (bracket v ^ w * F v : ℝ))) :
    ∃ G : 𝓢(V, ℝ), (∀ v, 0 ≤ G v) ∧
      ‖WeightedBesselPotentialSpace.ofSchwartz
        (G.postcompCLM Complex.ofRealCLM) - H‖ < ε ∧
      n[w,2,fun v => G v - F v] < ε := by
  obtain ⟨C, hC, hc⟩ := weightedBessel_norm_sq_le_fracDiff (b := w) hs₀ hs
  obtain ⟨hfrac, _⟩ := hc h₂ H hrep
  let δ := min ε (ε / √(2 * C))
  have hδ : 0 < δ := lt_min hε (by positivity)
  obtain ⟨G, hG, hL, hS⟩ := exists_nonneg_schwartz_weighted_fracDiff_sub_lt
    (ENNReal.ofReal_pos.mpr hδ) hs₀ hs hF h₂ hfrac
  let W := weightedSchwartzCLM w G
  let U : WeightedBesselPotentialSpace V ℂ s w 2 :=
    WeightedBesselPotentialSpace.ofSchwartz (G.postcompCLM Complex.ofRealCLM)
  have h₂G : MemLp (fun v => bracket v ^ w * G v) 2 volume := by
    simpa only [← weightedSchwartzCLM_apply] using W.memLp 2 volume
  have h₂' : MemLp (fun v => bracket v ^ w * (G v - F v)) 2 volume := by
    exact (h₂G.sub h₂).ae_eq (ae_of_all _ fun v => (mul_sub _ _ _).symm)
  let Z := W.postcompCLM Complex.ofRealCLM
  have hZ : SchwartzMap.smulLeftCLM ℂ (bracketWeight w)
      (G.postcompCLM Complex.ofRealCLM) = Z := by
    ext v
    rw [smulLeftCLM_bracketWeight_apply]
    simp [W, Z, weightedSchwartzCLM_apply, Complex.real_smul]
  have hU : BesselPotentialSpace.toL2 ℂ hs₀.le U.toBessel = Z.toLp 2 := by
    rw [WeightedBesselPotentialSpace.toBessel_ofSchwartz, hZ, BesselPotentialSpace.toL2_ofSchwartz]
  have hrep' : (BesselPotentialSpace.toL2 ℂ hs₀.le (U - H).toBessel : V → ℂ) =ᵐ[volume]
      (fun v => (bracket v ^ w * (G v - F v) : ℝ)) := by
    change (BesselPotentialSpace.toL2 ℂ hs₀.le
      (WeightedBesselPotentialSpace.toBesselₗ V ℂ s w 2 (U - H)) : V → ℂ) =ᵐ[volume] _
    rw [map_sub, map_sub]
    change ((BesselPotentialSpace.toL2 ℂ hs₀.le U.toBessel -
      BesselPotentialSpace.toL2 ℂ hs₀.le H.toBessel : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume] _
    rw [hU]
    filter_upwards [Lp.coeFn_sub (Z.toLp 2) (BesselPotentialSpace.toL2 ℂ hs₀.le H.toBessel),
      Z.coeFn_toLp 2, hrep] with v hv hz hf
    rw [hv, Pi.sub_apply, hz, hf]
    simp [Z, W, weightedSchwartzCLM_apply, mul_sub]
  obtain ⟨_, hn⟩ := hc h₂' (U - H) hrep'
  have hL' := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hL
  have hS' := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hS
  rw [ENNReal.toReal_ofReal hδ.le] at hL' hS'
  have hδeq : C * ((ε / √(2 * C)) ^ 2 + (ε / √(2 * C)) ^ 2) = ε ^ 2 := by
    have hC' : 0 < 2 * C := by positivity
    rw [div_pow, Real.sq_sqrt hC'.le]
    field_simp [hC.ne']
    ring
  have hsq : ‖U - H‖ ^ 2 < ε ^ 2 := by
    refine hn.trans_lt ?_
    rw [← hδeq]
    exact mul_lt_mul_of_pos_left (add_lt_add
      (pow_lt_pow_left₀ (hL'.trans_le (min_le_right _ _)) ENNReal.toReal_nonneg (by decide))
      (pow_lt_pow_left₀ (hS'.trans_le (min_le_right _ _)) ENNReal.toReal_nonneg (by decide))) hC
  exact ⟨G, hG, (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq, hL'.trans_le (min_le_left _ _)⟩

/-- Proposition 3.2, equation (3.14), for measurable velocity inputs in
the paper's weighted Lebesgue and Sobolev spaces. The non-cutoff pairing
is the extended real limit of the angular-cutoff pairings. -/
theorem exists_extendedWeightedSelfCollision_coercive_quantitative
    {K : CollisionKernel 3} {s γ k a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hk₁ : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ δ : ℝ≥0∞, ∃ α β D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < α ∧ 0 < β ∧ 0 < D ∧
      α = angularCosineLoss K 2 / 16 ∧
      ∀ {g f : V → ℝ}, Measurable g → Measurable f → N[3 + γ + 2 * s,1,g] ≤ δ →
        N[k + γ / 2,2,g] ≠ ⊤ → N[k + γ / 2,2,f] ≠ ⊤ →
        let F (v : V) := stdMaxwellian 3 v + g v
        (∀ᵐ v ∂volume, 0 ≤ F v) →
        ∀ H : WeightedBesselPotentialSpace V ℂ s (γ / 2) 2,
          (BesselPotentialSpace.toL2 ℂ hs₀.le H.toBessel : V → ℂ) =ᵐ[volume]
            (fun v => (bracket v ^ (k + γ / 2) * f v : ℝ)) →
          extendedWeightedSelfCollision K γ k F f ≤ Real.toEReal
            ((partnerAngularMoment K γ k).toReal * n[γ,1,f] *
              n[k + γ / 2,2,g] * n[k + γ / 2,2,f] +
            D * (n[k,2,f] ^ 2 + n[1 + γ,1,f] * n[k,2,g] * n[k,2,f]) -
            α * n[k + γ / 2,2,f] ^ 2 - β * ‖H‖ ^ 2) := by
  obtain ⟨δ, α, β, D, hδ, hδ₁, hα, hβ, hD, hαeq, hbound⟩ :=
    exists_extendedWeightedSelfCollision_coercive_fracDiff_quantitative
      hK hs₀ hs hfwd hk hkin hγ hγ₁ ha hc hC hang hk₁
  obtain ⟨M, hM, hEquiv⟩ := weightedBessel_norm_sq_le_fracDiff (b := γ / 2) hs₀ hs
  let β' := min (α / (2 * (1 + M))) (β / (1 + M))
  have hβ' : 0 < β' := lt_min (by positivity) (by positivity)
  have hβ₁ : β' * M ≤ α / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (1 + M))).mp
      (min_le_left (α / (2 * (1 + M))) (β / (1 + M)))
    nlinarith only [h, hβ'.le]
  have hβ₂ : β' * M ≤ β := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + M)).mp
      (min_le_right (α / (2 * (1 + M))) (β / (1 + M)))
    nlinarith only [h, hβ'.le]
  refine ⟨δ, α / 2, β', D, hδ, hδ₁, by positivity, hβ', hD, by rw [hαeq]; ring, ?_⟩
  intro g f hg hf hgs hg₂ hf₂ F hF H hrep
  let w (v : V) := bracket v ^ (k + γ / 2) * f v
  have hw : MemLp w 2 volume :=
    ⟨((continuous_bracket_rpow _).measurable.mul hf).aestronglyMeasurable, hf₂.lt_top⟩
  obtain ⟨hfrac, hnorm⟩ := hEquiv hw H hrep
  obtain ⟨g', hg', he, hPos⟩ := exists_ae_eq_nonnegative_maxwellian_add hg hF
  have hN (p : ℝ) (q : ℝ≥0∞) : N[p,q,g'] = N[p,q,g] :=
    eLpNorm_congr_ae (he.mono fun v hv => by simp only [hv])
  have hF' : (fun v => stdMaxwellian 3 v + g' v) =ᵐ[volume] F :=
    he.mono fun v hv => by simp only [F, hv]
  have ht := hbound hg' hf (by simpa only [hN] using hgs) (by simpa only [hN] using hg₂)
    hf₂ hPos hfrac
  rw [extendedWeightedSelfCollision_congr_ae K γ k hF' Filter.EventuallyEq.rfl, hN, hN] at ht
  refine ht.trans ?_
  rw [EReal.coe_le_coe_iff]
  let W := (eLpNorm w 2 volume).toReal
  let X := (fracDiffENorm volume univ 2 s w).toReal
  have h := mul_le_mul_of_nonneg_left hnorm hβ'.le
  change β' * ‖H‖ ^ 2 ≤ β' * (M * (W ^ 2 + X ^ 2)) at h
  nlinarith only [h, mul_le_mul_of_nonneg_right hβ₁ (sq_nonneg W),
    mul_le_mul_of_nonneg_right hβ₂ (sq_nonneg X)]

end KineticTheory.Boltzmann.AMSY

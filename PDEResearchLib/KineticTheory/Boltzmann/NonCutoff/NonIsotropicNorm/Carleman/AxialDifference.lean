import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.AxialWeights
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.PowerGaussian

/-!
# Axial Gaussian integrals of squared differences

Translation along the axis leaves the transverse weight invariant. After
splitting a squared difference, both terms can be estimated by averaging
the longitudinal factor against the length measure.
-/

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transverse bracket squared relative to a unit direction. -/
def transverseBracketSq (v e : E) : ℝ := 1 + ‖v‖ ^ 2 - ⟪v, e⟫ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `‖e‖ = 1`, then `transverseBracketSq (v - t • e) e` equals `transverseBracketSq v e`. -/
theorem transverseBracketSq_sub_smul (v e : E) (he : ‖e‖ = 1) (t : ℝ) :
    transverseBracketSq (v - t • e) e = transverseBracketSq v e := by
  simp only [transverseBracketSq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he,
    mul_one, sq_abs, inner_sub_left, real_inner_smul_left]
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

set_option maxHeartbeats 600000 in
/-- If the integrated longitudinal Gaussian factor is bounded by an
integrable axial bracket weight, the three-dimensional squared-difference
integral is bounded by the weighted squared (L^2) norm. -/
theorem lintegral_axial_gaussian_difference_le
    (hd : Module.finrank ℝ E = 3) {p q ρ : ℝ} (hp : -2 < p) (hq : 1 < q)
    (ν : Measure ℝ) [SFinite ν] {A : ℝ≥0∞}
    (hν : ∀ a : ℝ, (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(ρ * (a - t) ^ 2))) +
      ENNReal.ofReal (Real.exp (-(ρ * a ^ 2))) ∂ν) ≤ A * ENNReal.ofReal (bracket a ^ (-q)))
    : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : E → ℝ, Measurable g →
      (∫⁻ v : E, ∫⁻ e : sphere (0 : E) 1, (∫⁻ t : ℝ,
        ENNReal.ofReal (transverseBracketSq v e ^ (p / 2)) *
          ENNReal.ofReal (Real.exp (-(ρ * ⟪v, (e : E)⟫ ^ 2))) *
          ENNReal.ofReal ((g (v + t • (e : E)) - g v) ^ 2) ∂ν)
          ∂(volume : Measure E).toSphere) ≤
        (C * A) * (∫⁻ v : E, ENNReal.ofReal (bracket v ^ (p - 1) * g v ^ 2)) := by
  obtain ⟨D, hD, hA⟩ := exists_lintegral_toSphere_axial_bracket_weights_le hd hp hq
  refine ⟨2 * D, ENNReal.mul_ne_top (by norm_num) hD, fun g hg => ?_⟩
  let S := sphere (0 : E) 1
  let σ : Measure S := (volume : Measure E).toSphere
  let W (v : E) (e : S) := ENNReal.ofReal (transverseBracketSq v e ^ (p / 2))
  let N (a : ℝ) := ENNReal.ofReal (Real.exp (-(ρ * a ^ 2)))
  let U (v : E) := ENNReal.ofReal (g v ^ 2)
  let I (shift : Bool) (v : E) (e : S) (t : ℝ) :=
    W v e * N ⟪v, (e : E)⟫ * U (if shift then v + t • (e : E) else v)
  let J (shift : Bool) (v : E) (e : S) (t : ℝ) :=
    W v e * N (⟪v, (e : E)⟫ - if shift then t else 0) * U v
  have hW : Measurable fun x : E × S => W x.1 x.2 := by unfold W transverseBracketSq; fun_prop
  have hUg : Measurable U := (hg.pow_const 2).ennreal_ofReal
  have hI (b : Bool) : Measurable fun x : (E × S) × ℝ => I b x.1.1 x.1.2 x.2 := by
    cases b <;> unfold I <;> simp only [Bool.false_eq_true, if_false, if_true]
    all_goals
      apply Measurable.mul ((hW.comp measurable_fst).mul (by unfold N; fun_prop))
      exact hUg.comp (by fun_prop)
  have hJ (b : Bool) : Measurable fun x : (E × S) × ℝ => J b x.1.1 x.1.2 x.2 := by
    cases b <;> unfold J <;> simp only [Bool.false_eq_true, if_false, if_true]
    all_goals
      exact ((hW.comp measurable_fst).mul (by unfold N; fun_prop)).mul
        (hUg.comp (measurable_fst.comp measurable_fst))
  have hvSwap (F : E → S → ℝ → ℝ≥0∞)
      (hF : Measurable fun x : (E × S) × ℝ => F x.1.1 x.1.2 x.2) :
      (∫⁻ v : E, ∫⁻ e : S, (∫⁻ t : ℝ, F v e t ∂ν) ∂σ) =
        ∫⁻ e : S, (∫⁻ t : ℝ, (∫⁻ v : E, F v e t) ∂ν) ∂σ := by
    rw [lintegral_lintegral_swap hF.lintegral_prod_right'.aemeasurable]
    apply lintegral_congr
    intro e
    have hm : Measurable fun x : E × ℝ => F x.1 e x.2 :=
      hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    exact lintegral_lintegral_swap hm.aemeasurable
  have hshift (e : S) (t : ℝ) : (∫⁻ v : E, I true v e t) = ∫⁻ v : E, J true v e t := by
    rw [← lintegral_sub_right_eq_self (fun v : E => I true v e t) (t • (e : E))]
    apply lintegral_congr
    intro v
    have he := norm_eq_of_mem_sphere e
    have hi : ⟪v - t • (e : E), (e : E)⟫ = ⟪v, (e : E)⟫ - t := by
      simp [inner_sub_left, real_inner_smul_left, he]
    simp only [I, J, if_true, W, transverseBracketSq_sub_smul v e he, hi, sub_add_cancel]
  have hshift' : (∫⁻ v : E, ∫⁻ e : S, (∫⁻ t : ℝ, I true v e t ∂ν) ∂σ) =
      ∫⁻ v : E, ∫⁻ e : S, (∫⁻ t : ℝ, J true v e t ∂ν) ∂σ := by
    rw [hvSwap _ (hI true), hvSwap _ (hJ true)]
    exact lintegral_congr fun e => lintegral_congr (hshift e)
  have hpoint (v : E) (e : S) (t : ℝ) :
      W v e * N ⟪v, (e : E)⟫ * ENNReal.ofReal ((g (v + t • (e : E)) - g v) ^ 2) ≤
        2 * I true v e t + 2 * I false v e t := by
    have hsq := sq_nonneg (g (v + t • (e : E)) + g v)
    have he := ENNReal.ofReal_le_ofReal (show (g (v + t • (e : E)) - g v) ^ 2 ≤
        2 * g (v + t • (e : E)) ^ 2 + 2 * g v ^ 2 by nlinarith)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num),
      ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num), ENNReal.ofReal_ofNat] at he
    refine (mul_le_mul_right he _).trans_eq ?_
    simp only [I, U, if_true, Bool.false_eq_true, if_false, mul_add]
    ac_rfl
  let P : Measure ((E × S) × ℝ) := ((volume : Measure E).prod σ).prod ν
  have hIter (F : E → S → ℝ → ℝ≥0∞)
      (hF : Measurable fun x : (E × S) × ℝ => F x.1.1 x.1.2 x.2) :
      (∫⁻ v : E, ∫⁻ e : S, (∫⁻ t : ℝ, F v e t ∂ν) ∂σ) =
        ∫⁻ x : (E × S) × ℝ, F x.1.1 x.1.2 x.2 ∂P := by
    unfold P
    rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
  have hadd (F G : E → S → ℝ → ℝ≥0∞)
      (hF : Measurable fun x : (E × S) × ℝ => F x.1.1 x.1.2 x.2)
      (hG : Measurable fun x : (E × S) × ℝ => G x.1.1 x.1.2 x.2) :
      (∫⁻ v : E, ∫⁻ e : S, (∫⁻ t : ℝ, 2 * F v e t + 2 * G v e t ∂ν) ∂σ) =
        2 * (∫⁻ v : E, ∫⁻ e : S, (∫⁻ t : ℝ, F v e t ∂ν) ∂σ) +
        2 * (∫⁻ v : E, ∫⁻ e : S, (∫⁻ t : ℝ, G v e t ∂ν) ∂σ) := by
    have hF' : Measurable fun x : (E × S) × ℝ => (2 : ℝ≥0∞) * F x.1.1 x.1.2 x.2 :=
      measurable_const.mul hF
    have hG' : Measurable fun x : (E × S) × ℝ => (2 : ℝ≥0∞) * G x.1.1 x.1.2 x.2 :=
      measurable_const.mul hG
    rw [hIter (fun v e t => 2 * F v e t + 2 * G v e t) (hF'.add hG'),
      hIter F hF, hIter G hG, lintegral_add_left hF',
      lintegral_const_mul _ hF, lintegral_const_mul _ hG]
  let L (v : E) (e : S) (t : ℝ) :=
    W v e * U v * (N (⟪v, (e : E)⟫ - t) + N ⟪v, (e : E)⟫)
  have hL : Measurable fun x : (E × S) × ℝ => L x.1.1 x.1.2 x.2 :=
    ((hW.comp measurable_fst).mul (hUg.comp (measurable_fst.comp measurable_fst))).mul
      (by unfold N; fun_prop)
  have hcombine :
      (∫⁻ v : E, ∫⁻ e : S, (∫⁻ t : ℝ, 2 * I true v e t + 2 * I false v e t ∂ν) ∂σ) =
        2 * (∫⁻ v : E, ∫⁻ e : S, (∫⁻ t : ℝ, L v e t ∂ν) ∂σ) := by
    rw [hadd _ _ (hI true) (hI false), hshift']
    have hz (v : E) (e : S) (t : ℝ) :
        2 * J true v e t + 2 * J false v e t = 2 * L v e t := by
      simp only [J, L, Bool.false_eq_true, if_false, if_true, sub_zero, mul_add]
      ac_rfl
    have hz' : I false = J false := by
      funext v e t
      simp only [I, J, Bool.false_eq_true, if_false, sub_zero]
    rw [hz', ← hadd _ _ (hJ true) (hJ false)]
    simp_rw [hz]
    rw [hIter (fun v e t => 2 * L v e t) (measurable_const.mul hL), hIter _ hL,
      lintegral_const_mul _ hL]
  refine (lintegral_mono fun v => lintegral_mono fun e => lintegral_mono (hpoint v e)).trans ?_
  rw [hcombine, mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have hpv (v : E) :
      (∫⁻ e : S, (∫⁻ t : ℝ, L v e t ∂ν) ∂σ) ≤
        (D * A) * ENNReal.ofReal (bracket v ^ (p - 1) * g v ^ 2) := by
    have hm : Measurable fun e : S =>
        W v e * ENNReal.ofReal (bracket ⟪v, (e : E)⟫ ^ (-q)) :=
      (hW.comp (measurable_const.prodMk measurable_id)).mul
        ((continuous_bracket_rpow _).measurable.ennreal_ofReal.comp (by fun_prop))
    calc
      _ ≤ ∫⁻ e : S, (A * U v) * (W v e *
          ENNReal.ofReal (bracket ⟪v, (e : E)⟫ ^ (-q))) ∂σ := by
        apply lintegral_mono
        intro e
        have hn : Measurable fun t : ℝ => N (⟪v, (e : E)⟫ - t) + N ⟪v, (e : E)⟫ := by
          unfold N
          fun_prop
        simp only [L]
        rw [lintegral_const_mul _ hn]
        exact (mul_le_mul_right (hν ⟪v, (e : E)⟫) _).trans_eq (by ac_rfl)
      _ = _ * (∫⁻ e : S, W v e * ENNReal.ofReal (bracket ⟪v, (e : E)⟫ ^ (-q)) ∂σ) :=
        lintegral_const_mul _ hm
      _ ≤ (A * U v) * (D * ENNReal.ofReal (bracket v ^ (p - 1))) := by
        apply mul_le_mul_right
        have he (e : S) : W v e * ENNReal.ofReal (bracket ⟪v, (e : E)⟫ ^ (-q)) =
            ENNReal.ofReal (transverseBracketSq v e ^ (p / 2) *
              bracket ⟪v, (e : E)⟫ ^ (-q)) := by
          have hi := abs_real_inner_le_norm v (e : E)
          rw [norm_eq_of_mem_sphere e, mul_one] at hi
          have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
          rw [sq_abs] at hs
          exact (ENNReal.ofReal_mul (Real.rpow_nonneg
            (by unfold transverseBracketSq; linarith) _)).symm
        rw [lintegral_congr he]
        exact hA v
      _ = _ := by
        rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
        dsimp only [U]
        ac_rfl
  have hm : Measurable fun v : E => ENNReal.ofReal (bracket v ^ (p - 1) * g v ^ 2) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const 2)).ennreal_ofReal
  exact (lintegral_mono hpv).trans_eq ((lintegral_const_mul _ hm).trans (mul_assoc _ _ _))

/-- The shifted Gaussian integral on a plane perpendicular to a unit
direction has a bound uniform in that direction. The longitudinal
Gaussian factor is preserved. -/
theorem exists_lintegral_orthogonalPlane_gaussian_le
    (hd : Module.finrank ℝ E = 3) (α β : ℝ) (hα : -2 < α)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v e : E), ‖e‖ = 1 →
      (∫⁻ y : (ℝ ∙ e)ᗮ, ENNReal.ofReal
        (‖y‖ ^ α * bracket y ^ β * Real.exp (-(ρ * ‖v + (y : E)‖ ^ 2)))) ≤
        C * ENNReal.ofReal (transverseBracketSq v e ^ ((α + β) / 2)) *
          ENNReal.ofReal (Real.exp (-(ρ * ⟪v, e⟫ ^ 2))) := by
  let V := EuclideanSpace ℝ (Fin 2)
  obtain ⟨C, hC, hbound⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := V) α β 0 (by simpa [V, finrank_euclideanSpace_fin] using hα) hρ
  refine ⟨C, hC, fun v e he => ?_⟩
  let L := (ℝ ∙ e)ᗮ
  let a := ⟪v, e⟫
  have he₀ : e ≠ 0 := by intro h; simp [h] at he
  have hK := (ℝ ∙ e).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton he₀, hd] at hK
  have hL : Module.finrank ℝ L = 2 := by change 1 + Module.finrank ℝ L = 3 at hK; omega
  let u : L := ⟨v - a • e, (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr
    (by simp [a, inner_sub_left, real_inner_smul_left, he])⟩
  have hu : (u : E) + a • e = v := sub_add_cancel _ _
  let T : L ≃ₗᵢ[ℝ] V := ((stdOrthonormalBasis ℝ L).reindex (finCongr hL)).repr
  let F (z : V) := ENNReal.ofReal (‖z‖ ^ α * bracket z ^ β *
    Real.exp (-(ρ * ‖z + T u‖ ^ 2)))
  have hF : Measurable F := (((by fun_prop : Measurable fun z : V => ‖z‖ ^ α).mul
    (continuous_bracket_rpow β).measurable).mul (by fun_prop)).ennreal_ofReal
  have hSq (y : L) : ‖v + (y : E)‖ ^ 2 = ‖y + u‖ ^ 2 + a ^ 2 := by
    have ho : ⟪(↑(y + u) : E), a • e⟫ = 0 := by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (y + u).property, mul_zero]
    have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    have hform : (↑(y + u) : E) + a • e = v + (y : E) := by
      rw [Submodule.coe_add, add_assoc, hu, add_comm]
    rw [hform, Submodule.norm_coe, norm_smul, he, mul_one, ← pow_two, ← pow_two, ← pow_two,
      Real.norm_eq_abs, sq_abs] at hs
    exact hs
  have hbr : bracket (T u) ^ (α + β) =
      transverseBracketSq v e ^ ((α + β) / 2) := by
    have h₀ := hSq 0
    simp only [Submodule.coe_zero, add_zero, zero_add] at h₀
    rw [bracket_rpow_eq, T.norm_map]
    congr 1
    unfold transverseBracketSq
    dsimp only [a] at h₀
    linarith
  let B := ENNReal.ofReal (Real.exp (-(ρ * a ^ 2)))
  calc
    _ = ∫⁻ y : L, F (T y) * B := by
      apply lintegral_congr
      intro y
      simp only [F, ← map_add T, T.norm_map, bracket]
      rw [hSq, mul_add, neg_add, Real.exp_add, ← mul_assoc, ENNReal.ofReal_mul]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (bracket_rpow_nonneg _ _)) (Real.exp_nonneg _)
    _ = (∫⁻ z : V, F z) * B := by
      have hFT : Measurable fun y : L => F (T y) := hF.comp T.continuous.measurable
      rw [lintegral_mul_const _ hFT, T.measurePreserving.lintegral_comp hF]
    _ ≤ _ := by
      have h := hbound (T u)
      simp only [Real.rpow_zero, mul_one] at h
      rw [hbr] at h
      exact mul_le_mul_left h B

end PDEResLib

import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianPhase
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianWidth

/-!
# Collision energy with a general background

The cutoff estimate in AMUXY JFA (2012), Lemma 2.17.
-/

open MeasureTheory Metric Set Filter PDEResLib ComplexConjugate
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- If `M` is integrable and `∀ w, 0 ≤ M w`, then the nonnegative extended-real value of `(∫ w, M
w * ‖translationDiffSymbol (-w) z‖ ^ 2)` is the integral `∫⁻ w, ENNReal.ofReal (M w) *
ENNReal.ofReal (‖translationDiffSymbol (-w) z‖ ^ 2)`. -/
private theorem ofReal_integral_mul_translationDiffSymbol_sq_eq {M : Vel d → ℝ}
    (hM : Integrable M) (hM₀ : ∀ w, 0 ≤ M w) (z : Vel d) :
    ENNReal.ofReal (∫ w, M w * ‖translationDiffSymbol (-w) z‖ ^ 2) =
      ∫⁻ w, ENNReal.ofReal (M w) * ENNReal.ofReal (‖translationDiffSymbol (-w) z‖ ^ 2) := by
  have hi := integrable_mul_translationDiffSymbol_sq hM z
  have h₀ (w : Vel d) : 0 ≤ M w * ‖translationDiffSymbol (-w) z‖ ^ 2 :=
    mul_nonneg (hM₀ w) (sq_nonneg _)
  calc
    _ = ∫⁻ w, ENNReal.ofReal (M w * ‖translationDiffSymbol (-w) z‖ ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h₀)
    _ = _ := lintegral_congr fun w => ENNReal.ofReal_mul (hM₀ w)

/-- `‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ((p : ℂ) * v * conj u).re` equals `p * ‖u - v‖ ^ 2 + (1 - p) * (‖u‖ ^
2 + ‖v‖ ^ 2)`. -/
private theorem fourier_quadratic_eq (p : ℝ) (u v : ℂ) :
    ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ((p : ℂ) * v * conj u).re =
      p * ‖u - v‖ ^ 2 + (1 - p) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- If `0 ≤ p` and `p ≤ 1`, then the squared norm of `u - v` is bounded above by `2 * (‖u‖ ^ 2 +
‖v‖ ^ 2 - 2 * ((p : ℂ) * v * conj u).re)`. -/
private theorem norm_sub_sq_le_two_mul_fourier_quadratic {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (u v : ℂ) :
    ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ((p : ℂ) * v * conj u).re) := by
  have hx : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  rw [fourier_quadratic_eq]
  nlinarith [mul_nonneg h₀ (sq_nonneg ‖u - v‖),
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hx)]

/-- The upper estimate in Lemma 2.17, uniform in the angular cutoff,
with the homogeneous Fourier term left explicit. -/
theorem HasAngularTailBound.cutoff_collisionDifferenceEnergyWith_le_maxwellian_add_fourier
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hfwd : ∀ t < 0, K.ang t = 0)
    (hk : ∀ r, K.kin r = 1) {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi)
    {M g : Vel d → ℝ} (hMi : Integrable M) (hMm : Measurable M) (hM₀ : ∀ w, 0 ≤ M w)
    (hmass : ∫ w, M w = 1) (hgc : Continuous g) (hgi : Integrable g)
    (hg₂ : Integrable (fun v => g v ^ 2)) (hgF : Integrable (𝓕 (fun v => (g v : ℂ)))) :
    collisionDifferenceEnergyWith (K.angularTruncation ε) M g ≤
      4 * collisionDifferenceEnergyWith (K.angularTruncation ε) (maxwellian 1 0 1) g +
      (2 * (C : ℝ≥0∞) * ENNReal.ofReal ((4 + (2 * Real.pi) ^ 2) * angularMomentConst d s)) *
        (∫⁻ w, ENNReal.ofReal (M w) * ENNReal.ofReal (‖w‖ ^ (2 * s))) *
        (∫⁻ ξ : Vel d, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
          ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2)) := by
  let S := sphere (0 : Vel d) 1
  let R := K.angularTruncation ε
  let F := 𝓕 (fun v => (g v : ℂ))
  let M₀ (w : Vel d) := ENNReal.ofReal (M w)
  let U (ξ : Vel d) := ENNReal.ofReal (‖F ξ‖ ^ 2)
  let A (ξ : Vel d) (σ : S) := R.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖)
  let B (ξ : Vel d) (σ : S) := ENNReal.ofReal (K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖))
  let T (ξ : Vel d) (σ : S) :=
    ∫⁻ w, M₀ w * ENNReal.ofReal (‖translationDiffSymbol (-w) (postVelStar ξ 0 σ)‖ ^ 2)
  let W (ξ : Vel d) := ENNReal.ofReal (‖ξ‖ ^ (2 * s))
  let N := ∫⁻ w, M₀ w * W w
  let D := (C : ℝ≥0∞) * ENNReal.ofReal ((4 + (2 * Real.pi) ^ 2) * angularMomentConst d s)
  let Q (m : Vel d → ℝ) (ξ : Vel d) (σ : S) :=
    ‖F ξ‖ ^ 2 + ‖F (postVel ξ 0 σ)‖ ^ 2 -
      2 * (𝓕 (fun w => (m w : ℂ)) (postVelStar ξ 0 σ) * F (postVel ξ 0 σ) * conj (F ξ)).re
  let G : Vel d → ℝ := maxwellian 1 0 1
  let L (m : Vel d → ℝ) (ξ : Vel d) (σ : S) := ENNReal.ofReal (A ξ σ * Q m ξ σ)
  have hF : Continuous F := FourierL2.continuous_fourier_of_integrable hgi.ofReal
  have hGi : Integrable G := integrable_maxwellian one_pos
  let H := 𝓕 (fun w => (G w : ℂ))
  have hH : Continuous H := FourierL2.continuous_fourier_of_integrable hGi.ofReal
  have hA : Measurable (Function.uncurry A) :=
    (K.measurable_angularTruncation_ang h.measurable_ang ε).comp (by fun_prop)
  have hQ : Measurable (Function.uncurry (Q G)) := by
    change Measurable fun x : Vel d × S =>
      ‖F x.1‖ ^ 2 + ‖F (postVel x.1 0 x.2)‖ ^ 2 -
        2 * (H (postVelStar x.1 0 x.2) * F (postVel x.1 0 x.2) * conj (F x.1)).re
    fun_prop
  have hL : Measurable (Function.uncurry (L G)) := (hA.mul hQ).ennreal_ofReal
  have hBT (ξ : Vel d) : Measurable (fun σ : S => B ξ σ * T ξ σ) := by
    have ha : Measurable (B ξ) := (h.measurable_ang.comp (by fun_prop)).ennreal_ofReal
    have harg : Measurable (fun y : S × Vel d => (-y.2, postVelStar ξ 0 y.1)) := by fun_prop
    have hP := ((measurable_translationDiffSymbol.comp harg).norm.pow_const 2).ennreal_ofReal
    exact ha.mul (((hMm.ennreal_ofReal.comp measurable_snd).mul hP).lintegral_prod_right')
  have hpoint (ξ : Vel d) (σ : S) : L M ξ σ ≤ 4 * L G ξ σ + (2 * U ξ) * (B ξ σ * T ξ σ) := by
    let z := postVelStar ξ 0 σ
    let u := F ξ
    let v := F (postVel ξ 0 σ)
    let p := Real.exp (-(2 * 1 * Real.pi ^ 2 * ‖z‖ ^ 2))
    let e := ∫ w, M w * ‖translationDiffSymbol (-w) z‖ ^ 2
    have he : 0 ≤ e := integral_nonneg fun w => mul_nonneg (hM₀ w) (sq_nonneg _)
    have hAz : 0 ≤ A ξ σ := R.ang_nonneg _
    have hAzB : ENNReal.ofReal (A ξ σ) ≤ B ξ σ :=
      ENNReal.ofReal_le_ofReal (K.angularTruncation_ang_le _ _)
    have hp₀ : 0 ≤ p := Real.exp_nonneg _
    have hp₁ : p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hGq : Q G ξ σ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ((p : ℂ) * v * conj u).re := by
      dsimp only [Q, G, p, z, u, v]
      rw [fourier_centered_unit_maxwellian one_pos]
    have hDq : ‖u - v‖ ^ 2 ≤ 2 * Q G ξ σ := by
      rw [hGq]
      exact norm_sub_sq_le_two_mul_fourier_quadratic hp₀ hp₁ u v
    have hQ₀ : 0 ≤ Q G ξ σ := by linarith [sq_nonneg ‖u - v‖]
    have hMq : Q M ξ σ ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖u‖ ^ 2 * e :=
      fourier_collisionDifference_sq_le hMi hM₀ hmass z u v
    have hq : Q M ξ σ ≤ 4 * Q G ξ σ + 2 * ‖u‖ ^ 2 * e := by linarith
    change ENNReal.ofReal (A ξ σ * Q M ξ σ) ≤ 4 * ENNReal.ofReal (A ξ σ * Q G ξ σ) + _
    calc
      _ ≤ ENNReal.ofReal (A ξ σ * (4 * Q G ξ σ + 2 * ‖u‖ ^ 2 * e)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq hAz)
      _ = 4 * ENNReal.ofReal (A ξ σ * Q G ξ σ) +
          (2 * U ξ) * (ENNReal.ofReal (A ξ σ) * T ξ σ) := by
        rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
          mul_left_comm (A ξ σ) 4, ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
        have ht : ENNReal.ofReal e = T ξ σ :=
          ofReal_integral_mul_translationDiffSymbol_sq_eq hMi hM₀ z
        have hpref : ENNReal.ofReal (A ξ σ * (2 * ‖u‖ ^ 2 * e)) =
            ENNReal.ofReal (A ξ σ) * (2 * U ξ * T ξ σ) := by
          rw [ENNReal.ofReal_mul hAz, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖u‖ ^ 2),
            ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ht]
          norm_num [U, u]
        rw [hpref]
        norm_num [U, u]
        congr 1
        ac_rfl
      _ ≤ _ := add_le_add_right (mul_le_mul_right (mul_le_mul_left hAzB _) _) _
  have hinner (ξ : Vel d) :
      (∫⁻ σ : S, L M ξ σ ∂sphereMeasure d) ≤
        4 * (∫⁻ σ : S, L G ξ σ ∂sphereMeasure d) + (2 * D * N) * (W ξ * U ξ) := by
    have hLG : Measurable (L G ξ) := hL.of_uncurry_left
    have h₄ : Measurable (fun σ : S => 4 * L G ξ σ) := measurable_const.mul hLG
    refine (lintegral_mono (hpoint ξ)).trans ?_
    rw [lintegral_add_left h₄, lintegral_const_mul _ hLG, lintegral_const_mul _ (hBT ξ)]
    apply add_le_add_right
    refine (mul_le_mul_right
      (h.lintegral_lintegral_translationDiffSymbol_postVelStar_sq_le hd hs₀ hs hMm ξ) _).trans_eq ?_
    change (2 * U ξ) * (D * W ξ * N) = (2 * D * N) * (W ξ * U ξ)
    ac_rfl
  have hfreq (m : Vel d → ℝ) (hm : Integrable m) (hmm : Measurable m)
      (hm₀ : ∀ w, 0 ≤ m w) (hmmass : ∫ w, m w = 1) :
      collisionDifferenceEnergyWith R m g = ∫⁻ ξ : Vel d, ∫⁻ σ : S, L m ξ σ ∂sphereMeasure d :=
    cutoff_collisionDifferenceEnergyWith_eq_lintegral_fourier_of_mass_one
      hd h hfwd hs hk hε hm hmm hm₀ hmmass hgc hgi hg₂ hgF
  rw [hfreq M hMi hMm hM₀ hmass, show maxwellian 1 0 1 = G from rfl,
    hfreq G hGi continuous_maxwellian.measurable
      (maxwellian_nonneg zero_le_one zero_le_one) (integral_maxwellian one_pos)]
  refine (lintegral_mono hinner).trans_eq ?_
  have hm := hL.lintegral_prod_right (ν := sphereMeasure d)
  have hm₄ : Measurable (fun ξ : Vel d => 4 * ∫⁻ σ : S, L G ξ σ ∂sphereMeasure d) :=
    measurable_const.mul hm
  have hWU : Measurable (fun ξ : Vel d => W ξ * U ξ) :=
    (show Measurable W by unfold W; fun_prop).mul (hF.norm.pow 2).measurable.ennreal_ofReal
  rw [lintegral_add_left hm₄, lintegral_const_mul _ hm, lintegral_const_mul _ hWU]
  unfold D
  rw [← mul_assoc (2 : ℝ≥0∞) (C : ℝ≥0∞)]

/-- The general-background comparison after removing the angular cutoff.
The phase error is a homogeneous Fourier term of order s. -/
theorem HasAngularTailBound.collisionDifferenceEnergyWith_le_maxwellian_add_fourier
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : ∀ r, K.kin r = 1)
    {M g : Vel d → ℝ} (hMi : Integrable M) (hMm : Measurable M) (hM₀ : ∀ w, 0 ≤ M w)
    (hmass : ∫ w, M w = 1) (hgc : Continuous g) (hgi : Integrable g)
    (hg₂ : Integrable (fun v => g v ^ 2)) (hgF : Integrable (𝓕 (fun v => (g v : ℂ)))) :
    collisionDifferenceEnergyWith K M g ≤
      4 * collisionDifferenceEnergyWith K (maxwellian 1 0 1) g +
      (2 * (C : ℝ≥0∞) * ENNReal.ofReal ((4 + (2 * Real.pi) ^ 2) * angularMomentConst d s)) *
        (∫⁻ w, ENNReal.ofReal (M w) * ENNReal.ofReal (‖w‖ ^ (2 * s))) *
        (∫⁻ ξ : Vel d, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
          ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2)) := by
  obtain ⟨R, hkin, htail, hR0, _, hMeasure⟩ := h.exists_forward_representative hfwd
  have hchange (f : Vel d → ℝ) :
      collisionDifferenceEnergyWith K f g = collisionDifferenceEnergyWith R f g := by
    simp only [collisionDifferenceEnergyWith, hMeasure]
  have hkR (r : ℝ) : R.kin r = 1 := by rw [hkin, hk]
  have hkM : Measurable R.kin := by
    rw [show R.kin = fun _ => 1 from funext hkR]
    exact measurable_const
  rw [hchange M, hchange (maxwellian 1 0 1)]
  refine collisionDifferenceEnergyWith_le_of_angularTruncation_le R hkM
    htail.measurable_ang hMm hgc.measurable fun ε hε => ?_
  refine (htail.cutoff_collisionDifferenceEnergyWith_le_maxwellian_add_fourier hd hs₀ hs hR0
    hkR hε hMi hMm hM₀ hmass hgc hgi hg₂ hgF).trans (add_le_add_left ?_ _)
  exact mul_le_mul_right (collisionDifferenceEnergyWith_angularTruncation_le R hkM
    htail.measurable_ang continuous_maxwellian.measurable
    (maxwellian_nonneg zero_le_one zero_le_one) hgc.measurable ε) 4

/-- If `0 < b` and `0 ≤ x`, then `(b / (1 + b)) * min x 1` is bounded above by `1 - Real.exp (-(b
* x))`. -/
private theorem min_sq_le_exp_deficit {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    (b / (1 + b)) * min x 1 ≤ 1 - Real.exp (-(b * x)) := by
  have ht : 0 < 1 + b * x := by positivity
  have he : Real.exp (-(b * x)) ≤ (1 + b * x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ ht (by simpa only [add_comm] using Real.add_one_le_exp (b * x))
  refine le_trans ?_ (sub_le_sub_left he 1)
  rw [show 1 - (1 + b * x)⁻¹ = b * x / (1 + b * x) by field_simp; ring]
  rcases le_total x 1 with h | h
  · rw [min_eq_left h, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hb.le hx) ht (by nlinarith)
  · rw [min_eq_right h, mul_one, div_le_div_iff₀ (by positivity) ht]
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h)]

/-- The angular lower bound controls the high-frequency order-s Fourier
energy by the Maxwellian collision-difference energy. -/
theorem HasAngularTailBound.exists_lintegral_fourier_high_le_collisionDifferenceEnergyWith
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : ∀ r, K.kin r = 1) {a c : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi / 2)
    (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Continuous g → Integrable g →
      Integrable (fun v => g v ^ 2) → Integrable (𝓕 (fun v => (g v : ℂ))) →
      (∫⁻ ξ : Vel d in {ξ | a⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
        ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2)) ≤
        D * collisionDifferenceEnergyWith K (maxwellian 1 0 1) g := by
  obtain ⟨R, hkin, hR, hR0, hRang, hMeasure⟩ := h.exists_forward_representative hfwd
  have hkR (r : ℝ) : R.kin r = 1 := by rw [hkin, hk]
  have hkM : Measurable R.kin := by
    rw [show R.kin = fun _ => 1 from funext hkR]
    exact measurable_const
  have hlowR (θ : ℝ) (hθ : θ ∈ Ioc 0 a) :
      c * θ ^ (-1 - 2 * s) ≤ Real.sin θ ^ (d - 2) * R.ang (Real.cos θ) := by
    rw [hRang _ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
      hθ.2.trans haπ⟩)]
    exact hlow θ hθ
  obtain ⟨D, hD, hband⟩ := exists_lintegral_sphere_min_postVelStar_ge_of_local_lower
    R hR.measurable_ang hd hs₀.le ha (by linarith [Real.pi_pos]) hc hlowR
  let b : ℝ := 2 * Real.pi ^ 2
  have hb : 0 < b := by unfold b; positivity
  let m : ℝ := b / (1 + b)
  have hm : 0 < m := by unfold m; positivity
  let A := ENNReal.ofReal (m * D)
  have hA₀ : A ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hm hD)).ne'
  have hAtop : A ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨A⁻¹, by simp [hA₀], fun {g} hgc hgi hg₂ hgF => ?_⟩
  let G : Vel d → ℝ := maxwellian 1 0 1
  let S := sphere (0 : Vel d) 1
  let F := 𝓕 (fun v => (g v : ℂ))
  let U (ξ : Vel d) := ENNReal.ofReal (‖F ξ‖ ^ 2)
  let W (ξ : Vel d) := ENNReal.ofReal (‖ξ‖ ^ (2 * s))
  let E : Set (Vel d) := {ξ | a⁻¹ ≤ ‖ξ‖}
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let B (n : ℕ) (ξ : Vel d) (σ : S) := (R.angularTruncation (ε n)).ang (⟪ξ, σ⟫ / ‖ξ‖)
  let L (n : ℕ) (ξ : Vel d) (σ : S) :=
    ENNReal.ofReal (B n ξ σ * min (‖postVelStar ξ 0 σ‖ ^ 2) 1)
  let V (n : ℕ) (ξ : Vel d) := ENNReal.ofReal m * (∫⁻ σ : S, L n ξ σ ∂sphereMeasure d) * U ξ
  have hE : MeasurableSet E := measurableSet_le measurable_const continuous_norm.measurable
  have hF : Continuous F := FourierL2.continuous_fourier_of_integrable hgi.ofReal
  have hU : Measurable U := (hF.norm.pow 2).measurable.ennreal_ofReal
  have hW : Measurable W := by unfold W; fun_prop
  have hL (n : ℕ) : Measurable (Function.uncurry (L n)) := by
    have hbM := R.measurable_angularTruncation_ang hR.measurable_ang (ε n)
    have hB : Measurable (Function.uncurry (B n)) := hbM.comp (by fun_prop)
    exact (hB.mul (by fun_prop)).ennreal_ofReal
  have hV (n : ℕ) : Measurable (V n) :=
    (measurable_const.mul (hL n).lintegral_prod_right).mul hU
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hεI (n : ℕ) : ε n ∈ Ioc 0 Real.pi := by
    refine ⟨by unfold ε; positivity, ?_⟩
    exact ((inv_le_one₀ (by positivity)).2
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (by linarith [Real.pi_gt_three])
  have hev (ξ : Vel d) (hξ : ξ ∈ E) : ∀ᶠ n in atTop, A * (W ξ * U ξ) ≤ V n ξ := by
    have hr : 0 < ‖ξ‖ := (inv_pos.mpr ha).trans_le hξ
    filter_upwards [hε.eventually (eventually_lt_nhds (inv_pos.mpr (mul_pos two_pos hr)))]
      with n hn
    have hl := hband ξ hξ (ε n) hn
    rw [ENNReal.ofReal_mul hD.le] at hl
    unfold A V W
    rw [ENNReal.ofReal_mul hm.le, mul_assoc, mul_assoc, ← mul_assoc (ENNReal.ofReal D)]
    exact mul_le_mul_right (mul_le_mul_left hl (U ξ)) _
  have hlim (ξ : Vel d) : E.indicator (fun ξ => A * (W ξ * U ξ)) ξ ≤
      liminf (fun n => V n ξ) atTop := by
    by_cases hξ : ξ ∈ E
    · rw [Set.indicator_of_mem hξ]
      exact le_liminf_of_le (by isBoundedDefault) (hev ξ hξ)
    · rw [Set.indicator_of_notMem hξ]
      exact bot_le
  have hcut (n : ℕ) : (∫⁻ ξ, V n ξ) ≤ collisionDifferenceEnergyWith R G g := by
    refine le_trans ?_ (collisionDifferenceEnergyWith_angularTruncation_le R hkM
      hR.measurable_ang continuous_maxwellian.measurable
      (maxwellian_nonneg zero_le_one zero_le_one) hgc.measurable (ε n))
    rw [cutoff_collisionDifferenceEnergyWith_eq_lintegral_fourier_of_mass_one hd hR hR0 hs hkR
      (hεI n) (integrable_maxwellian one_pos) continuous_maxwellian.measurable
      (maxwellian_nonneg zero_le_one zero_le_one) (integral_maxwellian one_pos) hgc hgi hg₂ hgF]
    apply lintegral_mono
    intro ξ
    change V n ξ ≤ _
    unfold V
    rw [mul_comm (ENNReal.ofReal m), mul_assoc, ← lintegral_mul_const _ ((hL n).of_uncurry_left)]
    apply lintegral_mono
    intro σ
    dsimp only [L, U]
    rw [fourier_centered_unit_maxwellian one_pos]
    let p := Real.exp (-(b * ‖postVelStar ξ 0 σ‖ ^ 2))
    have hp₀ : 0 ≤ p := Real.exp_nonneg _
    have hp₁ : p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hB₀ : 0 ≤ B n ξ σ := (R.angularTruncation (ε n)).ang_nonneg _
    rw [← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul (mul_nonneg hB₀
      (le_min (sq_nonneg _) zero_le_one))]
    apply ENNReal.ofReal_le_ofReal
    simp only [mul_one]
    simp only [mul_assoc (B n ξ σ)]
    change B n ξ σ * (min (‖postVelStar ξ 0 σ‖ ^ 2) 1 * (m * ‖F ξ‖ ^ 2)) ≤
      B n ξ σ * (‖F ξ‖ ^ 2 + ‖F (postVel ξ 0 σ)‖ ^ 2 -
        2 * ((p : ℂ) * F (postVel ξ 0 σ) * conj (F ξ)).re)
    rw [fourier_quadratic_eq, ← mul_assoc (min _ _), mul_comm (min _ _) m]
    apply mul_le_mul_of_nonneg_left _ hB₀
    have hmin := min_sq_le_exp_deficit hb (sq_nonneg ‖postVelStar ξ 0 σ‖)
    exact (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans (by
      nlinarith [mul_nonneg hp₀ (sq_nonneg ‖F ξ - F (postVel ξ 0 σ)‖),
        mul_nonneg (sub_nonneg.mpr hp₁) (sq_nonneg ‖F (postVel ξ 0 σ)‖)])
  have htotal : A * (∫⁻ ξ in E, W ξ * U ξ) ≤ collisionDifferenceEnergyWith R G g := by
    have hmWU : Measurable (fun ξ : Vel d => W ξ * U ξ) := hW.mul hU
    rw [← lintegral_const_mul _ hmWU, ← lintegral_indicator hE]
    exact ((lintegral_mono hlim).trans (lintegral_liminf_le hV)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hcut))
  change (∫⁻ ξ in E, W ξ * U ξ) ≤ A⁻¹ * collisionDifferenceEnergyWith K G g
  have hchange : collisionDifferenceEnergyWith R G g = collisionDifferenceEnergyWith K G g := by
    simp only [collisionDifferenceEnergyWith, hMeasure]
  rw [← hchange]
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hA₀ hAtop, one_mul] using
    mul_le_mul_right htotal A⁻¹

/-- The inhomogeneous error in Lemma 2.17 is controlled by the Maxwellian
energy and the physical squared L² norm. -/
theorem HasAngularTailBound.exists_lintegral_fourier_le_collisionDifferenceEnergy_add_sq
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : ∀ r, K.kin r = 1) {a c : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi / 2) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Continuous g → Integrable g →
      Integrable (fun v => g v ^ 2) → Integrable (𝓕 (fun v => (g v : ℂ))) →
      (∫⁻ ξ : Vel d, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
        ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2)) ≤
        D * (collisionDifferenceEnergy K g + ∫⁻ v : Vel d, ENNReal.ofReal (g v ^ 2)) := by
  obtain ⟨D, hD, hhigh⟩ := h.exists_lintegral_fourier_high_le_collisionDifferenceEnergyWith
    hd hs₀ hs hfwd hk ha haπ hc hlow
  let B : ℝ≥0∞ := ENNReal.ofReal ((a⁻¹ : ℝ) ^ (2 * s))
  refine ⟨D + B, ENNReal.add_ne_top.mpr ⟨hD, ENNReal.ofReal_ne_top⟩,
    fun {g} hgc hgi hg₂ hgF => ?_⟩
  let E : Set (Vel d) := {ξ | a⁻¹ ≤ ‖ξ‖}
  let F := 𝓕 (fun v => (g v : ℂ))
  let U (ξ : Vel d) := ENNReal.ofReal (‖F ξ‖ ^ 2)
  let W (ξ : Vel d) := ENNReal.ofReal (‖ξ‖ ^ (2 * s))
  have hE : MeasurableSet E := measurableSet_le measurable_const continuous_norm.measurable
  have hgiC : Integrable (fun v => (g v : ℂ)) := hgi.ofReal
  have hFc : Continuous F := FourierL2.continuous_fourier_of_integrable hgiC
  have hUF : Measurable U := (hFc.norm.pow 2).measurable.ennreal_ofReal
  have hf₂ : Integrable (fun v => ‖(g v : ℂ)‖ ^ 2) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hg₂
  have hU : (∫⁻ ξ, U ξ) = ∫⁻ v : Vel d, ENNReal.ofReal (g v ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg₂ (ae_of_all _ fun _ => sq_nonneg _)]
    have he := FourierL2.lintegral_enorm_fourier_sq_eq_ofReal hgiC hf₂
    have hg (v : Vel d) : ‖(g v : ℂ)‖ ^ 2 = g v ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hx : (∫ v : Vel d, ‖(g v : ℂ)‖ ^ 2) = ∫ v : Vel d, g v ^ 2 :=
      integral_congr_ae (ae_of_all _ hg)
    calc
      _ = ∫⁻ ξ, ‖F ξ‖ₑ ^ 2 := lintegral_congr fun ξ => by
        change ENNReal.ofReal (‖F ξ‖ ^ 2) = ‖F ξ‖ₑ ^ 2
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ = _ := he.trans (congrArg ENNReal.ofReal hx)
  have hsmall : (∫⁻ ξ in Eᶜ, W ξ * U ξ) ≤ B * ∫⁻ ξ, U ξ := by
    refine (setLIntegral_mono' hE.compl (g := fun ξ => B * U ξ) fun ξ hξ => ?_).trans ?_
    · have hnot : ¬ a⁻¹ ≤ ‖ξ‖ := hξ
      have hx : ‖ξ‖ ≤ a⁻¹ := (lt_of_not_ge hnot).le
      exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hx (by positivity))) _
    · rw [lintegral_const_mul _ hUF]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  have hbig : (∫⁻ ξ in E, W ξ * U ξ) ≤ D * collisionDifferenceEnergy K g := by
    rw [← collisionDifferenceEnergyWith_stdMaxwellian]
    exact hhigh hgc hgi hg₂ hgF
  change (∫⁻ ξ, W ξ * U ξ) ≤ _
  rw [← lintegral_add_compl _ hE]
  refine (add_le_add hbig (hsmall.trans_eq (congrArg (B * ·) hU))).trans ?_
  rw [add_mul, mul_add D, mul_add B]
  exact add_le_add (le_add_right le_rfl) (le_add_left le_rfl)

/-- AMUXY JFA (2012), Lemma 2.17, on the Fourier-invertible core. The
remainder here only needs the unweighted squared L² norm of the test. -/
theorem HasAngularTailBound.exists_collisionDifferenceEnergyWith_sq_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : ∀ r, K.kin r = 1) {a c : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi / 2) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : Vel d → ℝ}, Measurable f →
      Integrable (fun v => f v ^ 2) → Continuous g → Integrable g →
      Integrable (fun v => g v ^ 2) → Integrable (𝓕 (fun v => (g v : ℂ))) →
      collisionDifferenceEnergyWith K (fun v => f v ^ 2) g ≤
        D * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (2 * s) * f v ^ 2)) *
          (collisionDifferenceEnergy K g + ∫⁻ v : Vel d, ENNReal.ofReal (g v ^ 2)) := by
  obtain ⟨D, hD, hFourier⟩ :=
    h.exists_lintegral_fourier_le_collisionDifferenceEnergy_add_sq hd hs₀ hs hfwd hk ha haπ hc hlow
  let A := 2 * (C : ℝ≥0∞) * ENNReal.ofReal ((4 + (2 * Real.pi) ^ 2) * angularMomentConst d s)
  refine ⟨4 + A * D, by unfold A; finiteness,
    fun {f g} hf hfi hgc hgi hg₂ hgF => ?_⟩
  let m : ℝ := ∫ v, f v ^ 2
  have hm₀ : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  rcases hm₀.eq_or_lt with hm | hm
  · have hz : (fun v => f v ^ 2) =ᵐ[(volume : Measure (Vel d))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hfi).mp hm.symm
    let Z := ((Vel d × Vel d) × sphere (0 : Vel d) 1)
    let ν : Measure Z := (volume.prod volume).prod (sphereMeasure d)
    have hstar : Measure.QuasiMeasurePreserving (fun x : Z => x.1.2) ν volume :=
      Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst
    have hzero₀ : ∀ᵐ x : Z ∂ν, f x.1.2 ^ 2 = 0 :=
      MeasureTheory.QuasiMeasurePreserving.ae hstar
        (p := fun v => f v ^ 2 = 0) hz
    have hzero : ∀ᵐ x : Z ∂K.collisionMeasure, f x.1.2 ^ 2 = 0 :=
      (withDensity_absolutelyContinuous ν _).ae_le hzero₀
    have he : collisionDifferenceEnergyWith K (fun v => f v ^ 2) g = 0 := by
      unfold collisionDifferenceEnergyWith
      calc
        _ = ∫⁻ _ : Z, (0 : ℝ≥0∞) ∂K.collisionMeasure := by
          apply lintegral_congr_ae
          filter_upwards [hzero] with x hx
          have hx' : f x.1.2 ^ 2 = 0 := hx
          simp only [hx', zero_mul, ENNReal.ofReal_zero]
        _ = _ := lintegral_zero
    rw [he]
    exact bot_le
  let M (v : Vel d) : ℝ := m⁻¹ * f v ^ 2
  let J := collisionDifferenceEnergy K g
  let Lg := ∫⁻ v : Vel d, ENNReal.ofReal (g v ^ 2)
  let Lf := ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (2 * s) * f v ^ 2)
  let N := ∫⁻ v : Vel d, ENNReal.ofReal (M v) * ENNReal.ofReal (‖v‖ ^ (2 * s))
  let T := ∫⁻ ξ : Vel d, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
    ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2)
  let H := ENNReal.ofReal m
  have hMm : Measurable M := measurable_const.mul (hf.pow_const 2)
  have hM₀ (v : Vel d) : 0 ≤ M v := mul_nonneg (inv_nonneg.mpr hm.le) (sq_nonneg _)
  have hmass : (∫ v, M v) = 1 := by
    unfold M
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  have hscale (v : Vel d) : f v ^ 2 = m * M v := by
    unfold M
    rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  have hH : H ≤ Lf := by
    unfold H Lf
    rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => sq_nonneg _)]
    apply lintegral_mono
    intro v
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_rpow (one_le_bracket v) (by positivity))
  have hHN : H * N ≤ Lf := by
    have hW : Measurable (fun v : Vel d => ENNReal.ofReal (‖v‖ ^ (2 * s))) := by fun_prop
    rw [show H * N = ∫⁻ v, H * (ENNReal.ofReal (M v) * ENNReal.ofReal (‖v‖ ^ (2 * s)))
      from (lintegral_const_mul _ (hMm.ennreal_ofReal.mul hW)).symm]
    apply lintegral_mono
    intro v
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul hm.le, ← hscale,
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm (f v ^ 2)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (norm_le_bracket _) (by positivity)) (sq_nonneg _))
  have htest : T ≤ D * (J + Lg) := hFourier hgc hgi hg₂ hgF
  have hmain : collisionDifferenceEnergyWith K M g ≤ 4 * J + A * N * T := by
    unfold J
    rw [← collisionDifferenceEnergyWith_stdMaxwellian]
    exact h.collisionDifferenceEnergyWith_le_maxwellian_add_fourier hd hs₀ hs hfwd hk
      (hfi.const_mul _) hMm hM₀ hmass hgc hgi hg₂ hgF
  rw [funext hscale, collisionDifferenceEnergyWith_mul_const_background K hm.le]
  change H * collisionDifferenceEnergyWith K M g ≤ (4 + A * D) * Lf * (J + Lg)
  calc
    _ ≤ H * (4 * J + A * N * T) := mul_le_mul_right hmain _
    _ = 4 * H * J + A * (H * N) * T := by rw [mul_add]; ac_rfl
    _ ≤ 4 * Lf * J + A * Lf * (D * (J + Lg)) := by
      exact add_le_add (mul_le_mul_left (mul_le_mul_right hH _) _)
        (mul_le_mul' (mul_le_mul_right hHN _) htest)
    _ ≤ 4 * Lf * (J + Lg) + A * Lf * (D * (J + Lg)) :=
      add_le_add_left (mul_le_mul_right (show J ≤ J + Lg from le_add_right le_rfl) _) _
    _ = _ := by rw [add_mul, add_mul]; ac_rfl

/-- AMUXY JFA (2012), Corollary 2.18, on the Fourier-invertible core.
The Maxwellian-difference term absorbs the physical L² remainder. -/
theorem HasAngularTailBound.exists_collisionDifferenceEnergyWith_sq_le_nonIsotropicEnergy
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : ∀ r, K.kin r = 1) {a c : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi / 2) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : Vel d → ℝ}, Measurable f →
      Integrable (fun v => f v ^ 2) → Continuous g → Integrable g →
      Integrable (fun v => g v ^ 2) → Integrable (𝓕 (fun v => (g v : ℂ))) →
      collisionDifferenceEnergyWith K (fun v => f v ^ 2) g ≤
        D * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (2 * s) * f v ^ 2)) *
          nonIsotropicEnergy K g := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨B, hB, hmain⟩ :=
    h.exists_collisionDifferenceEnergyWith_sq_le hd hs₀ hs hfwd hk ha haπ hc hlow
  have haπ' : a ≤ Real.pi := haπ.trans (by linarith [Real.pi_pos])
  have hkin (r : ℝ) (_ : 0 ≤ r) : K.kin r = r ^ (0 : ℝ) := by rw [hk, Real.rpow_zero]
  obtain ⟨D, hD, hweight⟩ := exists_lintegral_weighted_sq_le_nonIsotropicEnergy
    h.measurable_ang hd hs₀.le ha haπ' hc hlow hkin
  refine ⟨B * (1 + D), by finiteness, fun {f g} hf hfi hgc hgi hg₂ hgF => ?_⟩
  have hL : (∫⁻ v : Vel d, ENNReal.ofReal (g v ^ 2)) ≤ D * nonIsotropicEnergy K g := by
    refine (lintegral_mono (g := fun v : Vel d =>
      ENNReal.ofReal (bracket v ^ (0 + 2 * s) * g v ^ 2)) (fun v => ?_)).trans
        (hweight g hgc.measurable)
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_rpow (one_le_bracket v) (by positivity)))
  have hJ : collisionDifferenceEnergy K g ≤ nonIsotropicEnergy K g := by
    rw [nonIsotropicEnergy_eq_add]
    exact le_add_right le_rfl
  refine (hmain hf hfi hgc hgi hg₂ hgF).trans
    ((mul_le_mul_right (add_le_add hJ hL) _).trans_eq ?_)
  let E := nonIsotropicEnergy K g
  rw [show E + D * E = (1 + D) * E by rw [add_mul, one_mul]]
  ac_rfl

end KineticTheory.Boltzmann.NonCutoff

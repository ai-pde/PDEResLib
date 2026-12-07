import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment

/-! # Regular commutator terms in AMSY Proposition 3.2 -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume`. -/
local notation "N[" w "," p "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f
v) p volume)`. -/
local notation "n[" w "," p "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (w : ℝ) * f v) p volume)

/-- Weighted Lebesgue norm subadditivity for finite measurable inputs. -/
theorem norm_weighted_add_le_of_measurable (w : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {M g : V → ℝ} (hM : Measurable M) (hg : Measurable g)
    (h₁ : N[w,p,M] ≠ ⊤) (h₂ : N[w,p,g] ≠ ⊤) :
    n[w,p,M + g] ≤ n[w,p,M] + n[w,p,g] := by
  have hM' := (continuous_bracket_rpow w).measurable.mul hM
  have hg' := (continuous_bracket_rpow w).measurable.mul hg
  have hh := eLpNorm_add_le (μ := volume) hM'.aestronglyMeasurable hg'.aestronglyMeasurable hp
  have he : (fun v : V => bracket v ^ w * (M + g) v) =
      (fun v : V => bracket v ^ w * M v) + fun v : V => bracket v ^ w * g v := by
    ext v
    simp only [Pi.add_apply, mul_add]
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) hh
  rw [ENNReal.toReal_add h₁ h₂] at h
  rw [he]
  exact h

/-- The triangle inequality for a weighted Schwartz Lebesgue norm. -/
theorem norm_weighted_add_le (w : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (M g : S) :
    n[w,p,M + g] ≤ n[w,p,M] + n[w,p,g] := by
  have h : ((M + g : S) : V → ℝ) = (M : V → ℝ) + (g : V → ℝ) := rfl
  simp only [h]
  exact norm_weighted_add_le_of_measurable w hp M.continuous.measurable g.continuous.measurable
    (weightedSchwartz_eLpNorm_ne_top _ _ _) (weightedSchwartz_eLpNorm_ne_top _ _ _)

/-- Both regular estimates needed in (3.19) and (3.22).
The first bound incorporates the cosine factor in (3.15), so the coefficient
of the weighted square can be chosen arbitrarily small. -/
theorem exists_regular_weighted_self_bounds_of_measurable {K : CollisionKernel 3} {s γ k ε : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hk₁ : 9 / 2 ≤ k)
    (hε : 0 < ε) (M : S) :
    ∃ B > 0, ∀ {g f : V → ℝ}, Measurable g → Measurable f →
      N[2 + γ,1,g] ≠ ⊤ → N[k + γ / 2,2,g] ≠ ⊤ → N[k + γ / 2,2,f] ≠ ⊤ →
      n[2 + γ,1,g] ≤ 1 →
      let u (v : V) := bracket v ^ k * f v
      let P := (partnerAngularMoment K γ k).toReal * n[γ,1,f] *
        n[k + γ / 2,2,g] * n[k + γ / 2,2,f]
      let L := n[1 + γ,1,f] * n[k,2,g] * n[k,2,f]
      let R₀ := regularCosineCommutatorIntegrand k ((M : V → ℝ) + g) f u
      let R₁ := regularCommutatorIntegrand k ((M : V → ℝ) + g) f u
      Integrable R₀ K.collisionMeasure ∧ Integrable R₁ K.collisionMeasure ∧
        |∫ x, R₀ x ∂K.collisionMeasure| ≤
          P + B * (L + n[k,2,f] ^ 2) + ε * n[k + γ / 2,2,f] ^ 2 ∧
        |∫ x, R₁ x ∂K.collisionMeasure| ≤
          P + B * (L + n[k,2,f] ^ 2) + B * n[k + γ / 2,2,f] ^ 2 := by
  obtain ⟨A₀, hA₀, hR₀⟩ := exists_lintegral_regular_cosine_commutator_moment_le hγ hγ₁ hk₁
  obtain ⟨A₁, hA₁, hR₁⟩ := exists_lintegral_regular_commutator_second_moment_le hγ hγ₁ hk₁
  obtain ⟨D₀, hD₀, hb₀⟩ := exists_eLpNorm_weighted_one_le_two
    (p := γ) (k := k) (by linarith)
  obtain ⟨D₁, hD₁, hb₁⟩ := exists_eLpNorm_weighted_one_le_two
    (p := 1 + γ) (k := k) (by linarith)
  let J := commutatorAngularMoment K 2
  let P₀ := partnerAngularMoment K γ k
  have hJ : J ≠ ⊤ := commutatorAngularMoment_ne_top hK hfwd (by norm_num) (by linarith)
  have hP₀ : P₀ ≠ ⊤ := ne_top_of_le_ne_top hJ (partnerAngularMoment_le_second K (by linarith))
  let c := (A₀ + A₁).toReal * J.toReal
  let a := P₀.toReal * D₀.toReal * n[k + γ / 2,2,M]
  let b := D₁.toReal * n[k,2,M] + (n[2 + γ,1,M] + 1)
  let d := n[γ,1,M] + 1
  let B := 1 + c + c * b + a ^ 2 / ε + ε + c * d
  have hc : 0 ≤ c := by positivity
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hd : 0 ≤ d := by positivity
  have hc₀ : A₀.toReal * J.toReal ≤ c := mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA₀, hA₁⟩) (le_add_right le_rfl))
    ENNReal.toReal_nonneg
  have hc₁ : A₁.toReal * J.toReal ≤ c := mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA₀, hA₁⟩) (le_add_left le_rfl))
    ENNReal.toReal_nonneg
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro g f hgm hfm hg₂ hgFin hfFin hg u P L R₀ R₁
  let Φ : V → ℝ := (M : V → ℝ) + g
  have hΦm : Measurable Φ := M.continuous.measurable.add hgm
  have hum : Measurable u := (continuous_bracket_rpow k).measurable.mul hfm
  have hgk := ne_top_of_le_ne_top hgFin (weightedNorm_mono (by linarith : k ≤ k + γ / 2) 2 g)
  have hfk := ne_top_of_le_ne_top hfFin (weightedNorm_mono (by linarith : k ≤ k + γ / 2) 2 f)
  have hgγFin := ne_top_of_le_ne_top hg₂ (weightedNorm_mono (by linarith : γ ≤ 2 + γ) 1 g)
  have hN (w : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hFin : N[w,p,g] ≠ ⊤) :
      N[w,p,Φ] ≠ ⊤ := by
    let A (v : V) := bracket v ^ w * M v
    let B (v : V) := bracket v ^ w * g v
    have hA : Measurable A := (continuous_bracket_rpow _).measurable.mul M.continuous.measurable
    have hB : Measurable B := (continuous_bracket_rpow _).measurable.mul hgm
    have he : (fun v => bracket v ^ w * Φ v) = A + B := by
      funext v
      simp only [A, B, Φ, Pi.add_apply, mul_add]
    rw [he]
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨weightedSchwartz_eLpNorm_ne_top _ _ _, hFin⟩)
      (eLpNorm_add_le hA.aestronglyMeasurable hB.aestronglyMeasurable hp)
  have hAdd (w : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hFin : N[w,p,g] ≠ ⊤) :
      n[w,p,Φ] ≤ n[w,p,M] + n[w,p,g] :=
    norm_weighted_add_le_of_measurable w hp M.continuous.measurable hgm
      (weightedSchwartz_eLpNorm_ne_top _ _ _) hFin
  have hγf := ne_top_of_le_ne_top (ENNReal.mul_ne_top hD₀ hfk) (hb₀ hfm)
  have hγ₁f := ne_top_of_le_ne_top (ENNReal.mul_ne_top hD₁ hfk) (hb₁ hfm)
  let U := n[k,2,f]
  let W := n[k + γ / 2,2,f]
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hNu₀ : N[0,2,u] = N[k,2,f] := by
    simp only [Real.rpow_zero, one_mul, u]
  have hNu₁ : N[γ / 2,2,u] = N[k + γ / 2,2,f] := by
    congr 1
    funext v
    dsimp only [u]
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_comm]
  have hX₀ := ENNReal.toReal_mono (ENNReal.mul_ne_top hD₀ hfk)
    (hb₀ hfm)
  have hX₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top hD₁ hfk)
    (hb₁ hfm)
  simp only [ENNReal.toReal_mul] at hX₀ hX₁
  have hgγ : n[γ,1,g] ≤ 1 :=
    (ENNReal.toReal_mono hg₂
      (weightedNorm_mono (by linarith : γ ≤ 2 + γ) 1 g)).trans hg
  have hΦ₀ := hAdd k (by norm_num : (1 : ℝ≥0∞) ≤ 2) hgk
  have hΦ₁ := hAdd (k + γ / 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hgFin
  have hΦ₂ : n[2 + γ,1,Φ] ≤ n[2 + γ,1,M] + 1 :=
    (hAdd (2 + γ) le_rfl hg₂).trans (add_le_add_right hg _)
  have hΦγ : n[γ,1,Φ] ≤ d :=
    (hAdd γ le_rfl hgγFin).trans (add_le_add_right hgγ _)
  let X := P₀ * N[γ,1,f] * N[k + γ / 2,2,Φ] * N[k + γ / 2,2,f]
  let Y := N[1 + γ,1,f] * N[k,2,Φ] * N[k,2,f] + N[2 + γ,1,Φ] * N[k,2,f] ^ 2
  let T := N[γ,1,Φ] * N[k + γ / 2,2,f] ^ 2
  have hX : X ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hP₀ hγf)
      (hN _ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hgFin)) hfFin
  have hYa : N[1 + γ,1,f] * N[k,2,Φ] * N[k,2,f] ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hγ₁f
      (hN _ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hgk)) hfk
  have hYb : N[2 + γ,1,Φ] * N[k,2,f] ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (hN _ le_rfl hg₂) (ENNReal.pow_ne_top hfk)
  have hY : Y ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hYa, hYb⟩
  have hT : T ≠ ⊤ := ENNReal.mul_ne_top (hN _ le_rfl hgγFin) (ENNReal.pow_ne_top hfFin)
  have hB₀ : (∫⁻ x, ‖R₀ x‖ₑ ∂K.collisionMeasure) ≤ X + A₀ * J * Y := by
    simpa only [X, Y, J, P₀, Φ, R₀, hNu₀, hNu₁, pow_two, mul_assoc] using
      hR₀ hK.measurable_ang hfwd hk hkin hΦm hfm
        hum
  have hB₁ : (∫⁻ x, ‖R₁ x‖ₑ ∂K.collisionMeasure) ≤ X + A₁ * J * (Y + T) := by
    simpa only [X, Y, T, J, P₀, Φ, R₁, hNu₀, hNu₁, pow_two, mul_assoc] using
      hR₁ hK.measurable_ang hfwd hk hkin hΦm hfm
        hum
  have hm₀ := measurable_regularCosineCommutatorIntegrand k hΦm
    hfm hum
  have hm₁ := measurable_regularCommutatorIntegrand k hΦm
    hfm hum
  have hf₀ : A₀ * J * Y ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hA₀ hJ) hY
  have hf₁ : A₁ * J * (Y + T) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hA₁ hJ)
    (ENNReal.add_ne_top.mpr ⟨hY, hT⟩)
  have hi₀ : Integrable R₀ K.collisionMeasure := ⟨hm₀.aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr (hB₀.trans_lt (ENNReal.add_ne_top.mpr ⟨hX, hf₀⟩).lt_top)⟩
  have hi₁ : Integrable R₁ K.collisionMeasure := ⟨hm₁.aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr (hB₁.trans_lt (ENNReal.add_ne_top.mpr ⟨hX, hf₁⟩).lt_top)⟩
  have h₀ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX, hf₀⟩)
    ((enorm_integral_le_lintegral_enorm _).trans hB₀)
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX, hf₁⟩)
    ((enorm_integral_le_lintegral_enorm _).trans hB₁)
  rw [ENNReal.toReal_add hX hf₀] at h₀
  rw [ENNReal.toReal_add hX hf₁] at h₁
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add hY hT, toReal_enorm, Real.norm_eq_abs] at h₀ h₁
  have hXr : X.toReal ≤ P + a * U * W := by
    dsimp [X, P, a, U, W]
    simp only [ENNReal.toReal_mul]
    have hh : n[k + γ / 2,2,Φ] ≤ n[k + γ / 2,2,g] + n[k + γ / 2,2,M] := by
      simpa only [add_comm (n[k + γ / 2,2,M])] using hΦ₁
    calc
      _ ≤ P₀.toReal * n[γ,1,f] * (n[k + γ / 2,2,g] + n[k + γ / 2,2,M]) *
          n[k + γ / 2,2,f] := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) hW
      _ = P₀.toReal * n[γ,1,f] * n[k + γ / 2,2,g] * n[k + γ / 2,2,f] +
          (P₀.toReal * n[γ,1,f] * n[k + γ / 2,2,M]) * n[k + γ / 2,2,f] := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hX₀ (by positivity : 0 ≤
          P₀.toReal * n[k + γ / 2,2,M] * n[k + γ / 2,2,f])
        nlinarith only [hh]
  have hYr : Y.toReal ≤ L + b * U ^ 2 := by
    rw [show Y = _ + _ from rfl, ENNReal.toReal_add hYa hYb]
    dsimp [b, L, U]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
    have hh : n[k,2,Φ] ≤ n[k,2,g] + n[k,2,M] := by
      simpa only [add_comm (n[k,2,M])] using hΦ₀
    calc
      _ ≤ n[1 + γ,1,f] * (n[k,2,g] + n[k,2,M]) * n[k,2,f] +
          (n[2 + γ,1,M] + 1) * n[k,2,f] ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) hU)
          (mul_le_mul_of_nonneg_right hΦ₂ (sq_nonneg _))
      _ = n[1 + γ,1,f] * n[k,2,g] * n[k,2,f] + n[1 + γ,1,f] * n[k,2,M] * n[k,2,f] +
          (n[2 + γ,1,M] + 1) * n[k,2,f] ^ 2 := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hX₁ (by positivity : 0 ≤ n[k,2,M] * n[k,2,f])
        nlinarith only [hh]
  have hTr : T.toReal ≤ d * W ^ 2 := by
    dsimp [T, W]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
    exact mul_le_mul_of_nonneg_right hΦγ (sq_nonneg _)
  have hYoung : a * U * W ≤ a ^ 2 / ε * U ^ 2 + ε * W ^ 2 := by
    apply le_of_mul_le_mul_right _ hε
    rw [add_mul, mul_right_comm (a ^ 2 / ε), div_mul_cancel₀ _ hε.ne']
    nlinarith only [sq_nonneg (a * U - ε * W), (by positivity : 0 ≤ a * U * W * ε)]
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hY₀ : 0 ≤ Y.toReal := ENNReal.toReal_nonneg
  have hT₀ : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  have hB : c ≤ B := by
    dsimp only [B]
    linarith [mul_nonneg hc hb, div_nonneg (sq_nonneg a) hε.le, mul_nonneg hc hd]
  have hB₂ : c * b + a ^ 2 / ε ≤ B := by dsimp only [B]; linarith [mul_nonneg hc hd]
  have hB₃ : ε + c * d ≤ B := by
    dsimp only [B]
    linarith [mul_nonneg hc hb, div_nonneg (sq_nonneg a) hε.le]
  have hR₀' : |∫ x, R₀ x ∂K.collisionMeasure| ≤
      P + a * U * W + c * (L + b * U ^ 2) :=
    h₀.trans (add_le_add hXr (mul_le_mul hc₀ hYr hY₀ hc))
  have hR₁' : |∫ x, R₁ x ∂K.collisionMeasure| ≤
      P + a * U * W + c * (L + b * U ^ 2 + d * W ^ 2) :=
    h₁.trans (add_le_add hXr (mul_le_mul hc₁ (add_le_add hYr hTr) (add_nonneg hY₀ hT₀) hc))
  refine ⟨hi₀, hi₁, ?_, ?_⟩
  · change _ ≤ P + B * (L + U ^ 2) + ε * W ^ 2
    nlinarith only [hR₀', hYoung, mul_le_mul_of_nonneg_right hB hL,
      mul_le_mul_of_nonneg_right hB₂ (sq_nonneg U)]
  · change _ ≤ P + B * (L + U ^ 2) + B * W ^ 2
    nlinarith only [hR₁', hYoung, mul_le_mul_of_nonneg_right hB hL,
      mul_le_mul_of_nonneg_right hB₂ (sq_nonneg U),
      mul_le_mul_of_nonneg_right hB₃ (sq_nonneg W)]

/-- Both regular estimates needed in (3.19) and (3.22).
The first bound incorporates the cosine factor in (3.15), so the coefficient
of the weighted square can be chosen arbitrarily small. -/
theorem exists_regular_weighted_self_bounds {K : CollisionKernel 3} {s γ k ε : ℝ}
    {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hk₁ : 9 / 2 ≤ k)
    (hε : 0 < ε) (M : S) :
    ∃ B > 0, ∀ (g f : S), n[2 + γ,1,g] ≤ 1 →
      let u := weightedSchwartzCLM k f
      let P := (partnerAngularMoment K γ k).toReal * n[γ,1,f] *
        n[k + γ / 2,2,g] * n[k + γ / 2,2,f]
      let L := n[1 + γ,1,f] * n[k,2,g] * n[k,2,f]
      let R₀ := regularCosineCommutatorIntegrand k ((M + g : S) : V → ℝ) f u
      let R₁ := regularCommutatorIntegrand k ((M + g : S) : V → ℝ) f u
      Integrable R₀ K.collisionMeasure ∧ Integrable R₁ K.collisionMeasure ∧
        |∫ x, R₀ x ∂K.collisionMeasure| ≤
          P + B * (L + n[k,2,f] ^ 2) + ε * n[k + γ / 2,2,f] ^ 2 ∧
        |∫ x, R₁ x ∂K.collisionMeasure| ≤
          P + B * (L + n[k,2,f] ^ 2) + B * n[k + γ / 2,2,f] ^ 2 := by
  obtain ⟨B, hB, h⟩ := exists_regular_weighted_self_bounds_of_measurable
    hK hfwd hk hkin hs hγ hγ₁ hk₁ hε M
  refine ⟨B, hB, fun g f hg => ?_⟩
  have hu : (weightedSchwartzCLM k f : V → ℝ) = fun v => bracket v ^ k * f v :=
    funext (weightedSchwartzCLM_apply k f)
  have hsum : ((M + g : S) : V → ℝ) = (M : V → ℝ) + (g : V → ℝ) := rfl
  simpa only [hu, hsum] using
    h g.continuous.measurable f.continuous.measurable
      (weightedSchwartz_eLpNorm_ne_top _ _ _) (weightedSchwartz_eLpNorm_ne_top _ _ _)
      (weightedSchwartz_eLpNorm_ne_top _ _ _) hg

end KineticTheory.Boltzmann.AMSY

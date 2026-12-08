import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.ComponentForm

/-! # Translation defect of a weighted derivative form

The variational problem that defines the weighted Riesz lift uses a bilinear form
`F(u, v) = ∑_{a,b} ∫ B_{ab}(z) u_a(z) v_b(z)` on the stored components, with bounded Lipschitz
coefficients `B_{ab}`. For Nirenberg's difference-quotient argument we need
`F(τ_d u, v) - F(u, τ_{-d} v) = O(|d|) ‖u‖ ‖v‖`. Two sources contribute: the Lipschitz variation of
the coefficients, and the weight ratios `⟨v + d_v⟩^r / ⟨v⟩^r - 1 = O(|d_v|)` of the translations.

## Main results

* `exists_weightedComponentPairing_translation_bound`: one coefficient.
* `exists_weightedComponentForm_translation_bound`: the full matrix of coefficients.

## Proof outline

`weightedComponentPairing_translation_defect` writes the defect of one coefficient as a single
integral `∫ (m_L - m_R)(z) u_a(z) v_b(z - d)`. The two multipliers differ by `O(|d|)`. Indeed `m` is
Lipschitz, and each weight ratio `⟨v ± d_v⟩^r / ⟨v⟩^r` is within `C |d|` of one
(`exists_weightRatio_sub_one_le`). Cauchy–Schwarz and the translation invariance of Lebesgue measure
(`abs_integral_weighted_l2_mul_le`) finish the estimate.
-/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow V
local notation "L" => PhaseL2 3 3

/-! ### Elementary multiplier bounds -/

/-- `|⟨x + d⟩^r / ⟨x⟩^r - 1| ≤ C |d|` for `|d| ≤ 1/2`. -/
private theorem exists_weightRatio_sub_one_le (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x d : V), ‖d‖ ≤ 1 / 2 →
      ‖bracket (x + d) ^ r / bracket x ^ r - 1‖ ≤ C * ‖d‖ := by
  obtain ⟨C, hC, h⟩ := exists_bracketRpow_shift_sub_le (E := V) r
  refine ⟨C, hC, fun v d hd => ?_⟩
  rw [div_sub_one (bracket_rpow_pos v r).ne', norm_div,
    Real.norm_of_nonneg (bracket_rpow_pos v r).le, div_le_iff₀ (bracket_rpow_pos v r)]
  exact (h v d hd).trans_eq (by ring)

/-- A bounded measurable multiplier preserves `L²`. -/
private theorem memLp_mul_bounded {f m : Phase → ℝ} (hf : MemLp f 2 volume)
    (hm : Measurable m) {C : ℝ} (hC : ∀ z, ‖m z‖ ≤ C) :
    MemLp (fun z => m z * f z) 2 volume := by
  refine hf.of_le_mul (c := C) (hm.aestronglyMeasurable.mul hf.1) ?_
  exact ae_of_all _ fun z => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

/-- `|∫ m u (v ∘ (· + d))| ≤ C ‖u‖ ‖v‖` for a multiplier bounded by `C`, by Cauchy–Schwarz and
invariance of the measure under translation. -/
private theorem abs_integral_weighted_l2_mul_le (u v : L) (d : Phase)
    (m : Phase → ℝ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ z, ‖m z‖ ≤ C) :
    |∫ z, m z * u z * v (z + d)| ≤ C * ‖u‖ * ‖v‖ := by
  let q := Lp.compMeasurePreserving _ (phaseTranslationPreserving d) v
  have hq := Lp.coeFn_compMeasurePreserving v (phaseTranslationPreserving d)
  have e : (∫ z, m z * u z * v (z + d)) =
      ⟪C0Semigroup.mulL2 m hm.aestronglyMeasurable C hBound u, q⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq, C0Semigroup.coeFn_mulL2 m hm.aestronglyMeasurable C hBound u] with z hz hu
    change q z = v (z + d) at hz
    rw [Real.inner_apply, hu, hz]
  rw [e, show ‖v‖ = ‖q‖ from (Lp.norm_compMeasurePreserving v (phaseTranslationPreserving d)).symm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (C0Semigroup.norm_mulL2_le m hm.aestronglyMeasurable hBound hC)
        (norm_nonneg _))) (norm_nonneg _))

/-- The weight ratio `⟨v - d_v⟩^r / ⟨v⟩^r` is continuous. -/
private theorem continuous_weightRatio (r : ℝ) (d : Phase) :
    Continuous (fun z : Phase => bracket (z - d).2 ^ r / bracket z.2 ^ r) :=
  ((continuous_bracket_rpow r).comp (continuous_snd.comp (continuous_id.sub continuous_const))).div
    ((continuous_bracket_rpow r).comp continuous_snd) (fun _ => (bracket_rpow_pos _ _).ne')

/-- The inverse weight ratio `⟨v⟩^r / ⟨v - d_v⟩^r` is continuous. -/
private theorem continuous_weightRatio_inv (r : ℝ) (d : Phase) :
    Continuous (fun z : Phase => bracket z.2 ^ r / bracket (z - d).2 ^ r) :=
  ((continuous_bracket_rpow r).comp continuous_snd).div
    ((continuous_bracket_rpow r).comp (continuous_snd.comp (continuous_id.sub continuous_const)))
    (fun _ => (bracket_rpow_pos _ _).ne')

section

variable {I : PhaseDerivativeSet 3 3} {p : A → ℝ}

local notation "X" => PhaseSobolevSpace I (w ∘ p)
local notation "J" => PhaseDerivativeIndex I

/-! ### Translation defects of component forms -/

/-- Exact formula for the translation defect of one coefficient: a single integral with the
difference of the two translated, weight-corrected multipliers. -/
private theorem weightedComponentPairing_translation_defect (a b : J) (u v : X)
    (m : Phase → ℝ) (hm : Measurable m) {C : ℝ} (hC : ∀ z, ‖m z‖ ≤ C)
    (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2) (hneg : ‖(-d).2‖ ≤ 1 / 2) :
    let mLeft (z : Phase) := m (z - d) * (bracket (z - d).2 ^ p a.val / bracket z.2 ^ p a.val)
    let mRight (z : Phase) := m z * (bracket z.2 ^ p b.val / bracket (z - d).2 ^ p b.val)
    weightedComponentPairing a b m hm C hC (phaseEnergyTranslate d hd u) v -
      weightedComponentPairing a b m hm C hC u (phaseEnergyTranslate (-d) hneg v) =
      ∫ z, (mLeft z - mRight z) * u.components a z * v.components b (z - d) := by
  intro mLeft mRight
  rw [weightedComponentPairing_apply, weightedComponentPairing_apply]
  have hFirst : (∫ z, m z * (phaseEnergyTranslate d hd u).components a z * v.components b z) =
      ∫ z, mLeft z * u.components a z * v.components b (z - d) := by
    let F (z : Phase) := mLeft z * u.components a z * v.components b (z - d)
    change _ = ∫ z, F z
    rw [← (phaseTranslationPreserving d).integral_comp (Homeomorph.addRight d).measurableEmbedding
      F]
    apply integral_congr_ae
    filter_upwards [phaseEnergyTranslate_component d hd u a] with z hz
    rw [hz]
    simp only [F, mLeft, add_sub_cancel_right]
    ring
  have hSecond : (∫ z, m z * u.components a z * (phaseEnergyTranslate (-d) hneg v).components b z) =
      ∫ z, mRight z * u.components a z * v.components b (z - d) := by
    apply integral_congr_ae
    filter_upwards [phaseEnergyTranslate_component (-d) hneg v b] with z hz
    rw [hz]
    simp only [mRight, ← sub_eq_add_neg]
    ring
  rw [hFirst, hSecond]
  have hInt (f : Phase → ℝ) (hf : Measurable f) {D : ℝ} (hD : ∀ z, ‖f z‖ ≤ D) :
      Integrable (fun z => f z * u.components a z * v.components b (z - d)) volume := by
    have hv := (Lp.memLp (v.components b)).comp_measurePreserving (phaseTranslationPreserving (-d))
    have h := (memLp_mul_bounded (Lp.memLp (u.components a)) hf hD).integrable_mul hv
    change Integrable (fun z => f z * u.components a z * v.components b (z + -d)) volume at h
    simpa only [← sub_eq_add_neg] using h
  have hShift := weightRatio_inv_bound
  have hA (z : Phase) : ‖mLeft z‖ ≤ C * 2 ^ |p a.val| := by
    rw [show mLeft z = m (z - d) * (bracket (z - d).2 ^ p a.val / bracket (z - d + d).2 ^ p a.val)
      by
      simp only [mLeft, sub_add_cancel]]
    exact (norm_mul _ _).le.trans
      (mul_le_mul (hC _) (hShift (p a.val) d hd (z - d)) (norm_nonneg _) (le_trans (norm_nonneg (m
        z)) (hC z)))
  have hB (z : Phase) : ‖mRight z‖ ≤ C * 2 ^ |p b.val| := by
    change ‖m z * (bracket z.2 ^ p b.val / bracket (z + -d).2 ^ p b.val)‖ ≤ _
    exact (norm_mul _ _).le.trans
      (mul_le_mul (hC _) (hShift (p b.val) (-d) hneg z) (norm_nonneg _) (le_trans (norm_nonneg (m
        z)) (hC z)))
  have hLeft : Measurable mLeft :=
    (hm.comp (measurable_id.sub_const d)).mul (continuous_weightRatio (p a.val) d).measurable
  have hRight : Measurable mRight := hm.mul (continuous_weightRatio_inv (p b.val) d).measurable
  rw [← integral_sub (hInt mLeft hLeft hA) (hInt mRight hRight hB)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by ring

/-- Translating the two test slots in opposite directions changes one coefficient pairing by at most
`B |d| ‖u‖ ‖v‖`, an error of the size of the displacement. -/
theorem exists_weightedComponentPairing_translation_bound
    (a b : J) (m : Phase → ℝ) (hm : Measurable m) {C D : ℝ} (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D)
    (hC : ∀ z, ‖m z‖ ≤ C) (hD : ∀ x y, ‖m x - m y‖ ≤ D * ‖x - y‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u v : X) (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
      (hneg : ‖(-d).2‖ ≤ 1 / 2),
      |weightedComponentPairing a b m hm C hC (phaseEnergyTranslate d hd u) v -
        weightedComponentPairing a b m hm C hC u (phaseEnergyTranslate (-d) hneg v)| ≤
      B * ‖d‖ * ‖u‖ * ‖v‖ := by
  obtain ⟨A₁, hA₁, hR₁⟩ := exists_weightRatio_sub_one_le (p a.val)
  obtain ⟨A₂, hA₂, hR₂⟩ := exists_weightRatio_sub_one_le (p b.val)
  let B := C * A₁ + D + C * A₂
  refine ⟨B, by positivity, fun u v d hd hneg => ?_⟩
  rw [weightedComponentPairing_translation_defect a b u v m hm hC d hd hneg]
  let R₁ (z : Phase) := bracket (z - d).2 ^ p a.val / bracket z.2 ^ p a.val
  let R₂ (z : Phase) := bracket z.2 ^ p b.val / bracket (z - d).2 ^ p b.val
  let M (z : Phase) := m (z - d) * R₁ z - m z * R₂ z
  have hRatio₁ (z : Phase) : ‖R₁ z - 1‖ ≤ A₁ * ‖d‖ := by
    have h := hR₁ (z.2) (-d.2) (by simpa only [norm_neg] using hd)
    have h' : ‖R₁ z - 1‖ ≤ A₁ * ‖d.2‖ := by
      simpa only [R₁, sub_eq_add_neg, Prod.snd_add, Prod.snd_neg, norm_neg] using h
    exact h'.trans (mul_le_mul_of_nonneg_left (norm_snd_le d) hA₁)
  have hRatio₂ (z : Phase) : ‖R₂ z - 1‖ ≤ A₂ * ‖d‖ := by
    have h := hR₂ (z - d).2 d.2 hd
    have h' : ‖R₂ z - 1‖ ≤ A₂ * ‖d.2‖ := by
      simpa only [R₂, Prod.snd_sub, sub_add_cancel] using h
    exact h'.trans (mul_le_mul_of_nonneg_left (norm_snd_le d) hA₂)
  have hM (z : Phase) : ‖M z‖ ≤ B * ‖d‖ := by
    have he : M z = m (z - d) * (R₁ z - 1) + (m (z - d) - m z) - m z * (R₂ z - 1) := by
      simp only [M]
      ring
    have hMid : ‖m (z - d) - m z‖ ≤ D * ‖d‖ := by
      simpa only [sub_sub_cancel_left, norm_neg] using hD (z - d) z
    rw [he]
    calc
      _ ≤ ‖m (z - d) * (R₁ z - 1)‖ + ‖m (z - d) - m z‖ + ‖m z * (R₂ z - 1)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C * (A₁ * ‖d‖) + D * ‖d‖ + C * (A₂ * ‖d‖) := by
        simp only [norm_mul]
        exact add_le_add (add_le_add
          (mul_le_mul (hC _) (hRatio₁ z) (norm_nonneg _) hC₀) hMid)
          (mul_le_mul (hC _) (hRatio₂ z) (norm_nonneg _) hC₀)
      _ = _ := by simp only [B]; ring
  have hMeas : Measurable M :=
    ((hm.comp (measurable_id.sub_const d)).mul (continuous_weightRatio (p a.val) d).measurable).sub
      (hm.mul (continuous_weightRatio_inv (p b.val) d).measurable)
  have h := abs_integral_weighted_l2_mul_le (u.components a) (v.components b) (-d)
    M hMeas (by positivity : 0 ≤ B * ‖d‖) hM
  have h' : |∫ z, M z * u.components a z * v.components b (z - d)| ≤
      B * ‖d‖ * ‖u.components a‖ * ‖v.components b‖ := by
    simpa only [← sub_eq_add_neg] using h
  exact h'.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ a) (by positivity))
    (PiLp.norm_apply_le _ b) (norm_nonneg _) (by positivity))

/-- A finite matrix of bounded Lipschitz coefficients has a uniform translation defect
`C' |d| ‖u‖ ‖v‖` on the weighted phase energy. The constant is the sum of the constants of
`exists_weightedComponentPairing_translation_bound` over all entries. -/
theorem exists_weightedComponentForm_translation_bound
    (B : J → J → Phase → ℝ) (hB : ∀ a b, Measurable (B a b)) {C D : ℝ}
    (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D) (hC : ∀ a b z, ‖B a b z‖ ≤ C)
    (hD : ∀ a b x y, ‖B a b x - B a b y‖ ≤ D * ‖x - y‖) :
    let F := weightedComponentForm (p := p) B hB C hC
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (u v : X) (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
      (hneg : ‖(-d).2‖ ≤ 1 / 2),
      |F (phaseEnergyTranslate d hd u) v - F u (phaseEnergyTranslate (-d) hneg v)| ≤
        C' * ‖d‖ * ‖u‖ * ‖v‖ := by
  intro F
  have h (a b : J) := exists_weightedComponentPairing_translation_bound (p := p) a b
    (B a b) (hB a b) hC₀ hD₀ (hC a b) (hD a b)
  choose K hK h using h
  refine ⟨∑ a, ∑ b, K a b, Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hK a b)),
    fun u v d hd hneg => ?_⟩
  let f (a b : J) := weightedComponentPairing a b (B a b) (hB a b) C (hC a b)
    (phaseEnergyTranslate d hd u) v -
      weightedComponentPairing a b (B a b) (hB a b) C (hC a b) u (phaseEnergyTranslate (-d) hneg v)
  have he : F (phaseEnergyTranslate d hd u) v - F u (phaseEnergyTranslate (-d) hneg v) =
      ∑ a, ∑ b, f a b := by
    simp only [F, weightedComponentForm, sum_apply, f, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ a, ∑ b, |f a b| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a, ∑ b, K a b * ‖d‖ * ‖u‖ * ‖v‖ :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b u v d hd hneg
    _ = _ := by simp only [Finset.sum_mul]

end

end KineticTheory.Boltzmann.AMUXY.JFA

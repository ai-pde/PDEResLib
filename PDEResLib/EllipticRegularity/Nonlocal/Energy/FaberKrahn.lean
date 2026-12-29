import PDEResLib.EllipticRegularity.Nonlocal.Energy.ChangeOfVariables

/-!
# A local fractional Faber–Krahn inequality

The gain of integrability in the De Giorgi iteration for fractional De Giorgi classes. In
`E = EuclideanSpace ℝ (Fin d)`, `d ≥ 1`, `s > 0`: if `w` vanishes on `B_ρ(x₀) ∖ A`, `A ⊆ B_ρ(x₀)`,
then for `ρ' < ρ`

  `∫_{B_{ρ'}} w² ≤ C |A|^{2s/d} ( ∫_{B_ρ} ∫_{B_ρ} |w(x) − w(y)|² |x − y|^{−d−2s} dy dx
                                  + (ρ − ρ')^{−2s} ∫_{B_ρ} w² )`

with `C = C(d, s)` (`exists_faberKrahn`). Proof: let `|B_R| = 2|A|`. If `R ≤ ρ − ρ'`, every
`x ∈ A ∩ B_{ρ'}` sees the set `B_R(x) ∖ A ⊆ B_ρ`, of measure `≥ |A|`, on which `w = 0` and
`|x − y|^{−d−2s} ≥ R^{−d−2s}`; so the inner integral is `≥ w(x)² |A| R^{−d−2s} ≈ w(x)² |A|^{−2s/d}`.
If `R > ρ − ρ'`, then `1 ≲ |A|^{2s/d} (ρ − ρ')^{−2s}`. This replaces the fractional Sobolev
inequality (and the cutoff argument) of Di Castro–Kuusi–Palatucci, with the same exponent.
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Gagliardo integrand `|w(x) − w(y)|² |x − y|^{−d−2s}`. -/
local notation "K" s:max w:max x:max y:max =>
  ENNReal.ofReal ((w x - w y) ^ 2 * ‖x - y‖ ^ (-((d : ℝ) + 2 * s)))

/-- **Inner lower bound**: if `x ∈ A`, `B_R(x) ⊆ B_ρ(x₀)` and `w = 0` on `B_ρ(x₀) ∖ A`, then
`w(x)² R^{−d−2s} |B_R(x) ∖ A| ≤ ∫_{B_ρ(x₀)} |w(x) − w(y)|² |x − y|^{−d−2s} dy`. -/
theorem inner_lower_bound {s : ℝ} (hs : 0 ≤ s) {w : E → ℝ} {A : Set E} (hA : MeasurableSet A)
    {x₀ x : E} {ρ R : ℝ} (hw : ∀ y ∈ ball x₀ ρ, y ∉ A → w y = 0) (hx : x ∈ A)
    (hR : ball x R ⊆ ball x₀ ρ) :
    ENNReal.ofReal (w x ^ 2 * R ^ (-((d : ℝ) + 2 * s))) * volume (ball x R \ A) ≤
      ∫⁻ y in ball x₀ ρ, K s w x y := by
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' (measurableSet_ball.diff hA) fun y hy ↦ ?_).trans
    (lintegral_mono_set (Set.sdiff_subset.trans hR))
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy.2 (h ▸ hx))
  rw [hw y (hR hy.1) hy.2, sub_zero]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hxy ?_ (by linarith [d.cast_nonneg (α := ℝ)])) (sq_nonneg _))
  rw [← dist_eq_norm, dist_comm]
  exact (mem_ball.mp hy.1).le

/-- If `w = 0` on `B_ρ(x₀) ∖ A` and `|A| = 0`, then `∫_{B_ρ'(x₀)} w² = 0` for `ρ' ≤ ρ`. -/
theorem setLIntegral_sq_eq_zero_of_volume_eq_zero {w : E → ℝ} {A : Set E} {x₀ : E} {ρ ρ' : ℝ}
    (hρ : ρ' ≤ ρ) (hw : ∀ y ∈ ball x₀ ρ, y ∉ A → w y = 0) (hA0 : volume A = 0) :
    ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (w x ^ 2) = 0 := by
  rw [← lintegral_zero (μ := volume.restrict (ball x₀ ρ'))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hA0),
    ae_restrict_mem measurableSet_ball] with x hxA hx
  rw [hw x (ball_subset_ball hρ hx) hxA]
  simp

/-- **Local fractional Faber–Krahn inequality.** -/
theorem exists_faberKrahn (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {ρ' ρ : ℝ}, 0 < ρ' → ρ' < ρ → ∀ (w : E → ℝ) (A : Set E),
      MeasurableSet A → A ⊆ ball x₀ ρ → (∀ y ∈ ball x₀ ρ, y ∉ A → w y = 0) →
      ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (w x ^ 2) ≤
        ENNReal.ofReal C * volume A ^ (2 * s / d) *
          ((∫⁻ x in ball x₀ ρ, ∫⁻ y in ball x₀ ρ, K s w x y) +
            ENNReal.ofReal ((ρ - ρ') ^ (-(2 * s))) * ∫⁻ x in ball x₀ ρ,
            ENNReal.ofReal (w x ^ 2)) := by
  set V := (volume (ball (0 : E) 1)).toReal
  have hV : 0 < V := volume_real_ball_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set γ := 2 * s / d with hγ
  have hγ0 : 0 < γ := by positivity
  refine ⟨(2 / V) ^ (1 + γ) + (2 / V) ^ γ, by positivity, ?_⟩
  intro x₀ ρ' ρ hρ' hρρ w A hA hAρ hw
  set G := ∫⁻ x in ball x₀ ρ, ∫⁻ y in ball x₀ ρ, K s w x y
  set I := ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (w x ^ 2)
  have hAt : volume A ≠ ⊤ := ((measure_mono hAρ).trans_lt measure_ball_lt_top).ne
  rcases eq_or_ne (volume A) 0 with hA0 | hA0
  · rw [setLIntegral_sq_eq_zero_of_volume_eq_zero hρρ.le hw hA0]
    simp
  set a := (volume A).toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAt
  have haA : volume A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAt).symm
  -- the radius `R` with `|B_R| = 2|A|`
  set R := (2 * a / V) ^ (1 / (d : ℝ))
  have hR : 0 < R := by positivity
  have hRd : R ^ d = 2 * a / V := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd'.ne',
      Real.rpow_one]
  have hR2s : R ^ (2 * s) = (2 * a / V) ^ γ := by
    rw [← Real.rpow_mul (by positivity), hγ]; ring_nf
  have hAγ : volume A ^ γ = ENNReal.ofReal (a ^ γ) := by
    rw [haA, ENNReal.ofReal_rpow_of_nonneg ha.le hγ0.le]
  have hmono : ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (w x ^ 2) ≤ I :=
    lintegral_mono_set (ball_subset_ball hρρ.le)
  rcases le_or_gt R (ρ - ρ') with hRρ | hRρ
  · -- small `A`: the nonlocal Poincaré bound
    have hdiff : ∀ x, ENNReal.ofReal a ≤ volume (ball x R \ A) := fun x ↦ by
      have h1 : volume (ball x R) = ENNReal.ofReal (2 * a) := by
        rw [volume_ball_eq x hR, measureReal_def, hRd, div_mul_cancel₀ _ hV.ne']
      have h2 := le_measure_sdiff (μ := volume) (s₁ := ball x R) (s₂ := A)
      rw [h1, haA, ← ENNReal.ofReal_sub _ ha.le, show 2 * a - a = a by ring] at h2
      exact h2
    set c := a * R ^ (-((d : ℝ) + 2 * s))
    have hc : 0 < c := by positivity
    have hpt : ∀ x ∈ ball x₀ ρ', ENNReal.ofReal c * ENNReal.ofReal (w x ^ 2) ≤
        ∫⁻ y in ball x₀ ρ, K s w x y := fun x hx ↦ by
      by_cases hxA : x ∈ A
      · have hball : ball x R ⊆ ball x₀ ρ := ball_subset_ball' (by
          rw [mem_ball] at hx; linarith)
        refine le_trans ?_ ((mul_le_mul' le_rfl (hdiff x)).trans
          (inner_lower_bound hs.le hA hw hxA hball))
        rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      · rw [hw x (ball_subset_ball hρρ.le hx) hxA]
        simp
    have hG : ENNReal.ofReal c * ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (w x ^ 2) ≤ G := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (setLIntegral_mono' measurableSet_ball hpt).trans
        (lintegral_mono_set (ball_subset_ball hρρ.le))
    have hcinv : c⁻¹ = (2 / V) ^ (1 + γ) * a ^ γ := by
      have e1 : c⁻¹ = a⁻¹ * (R ^ d * R ^ (2 * s)) := by
        simp only [c, mul_inv, Real.rpow_neg hR.le, inv_inv]
        rw [Real.rpow_add hR, Real.rpow_natCast]
      rw [e1, hRd, hR2s, show 2 * a / V = 2 / V * a by ring, Real.mul_rpow (by positivity) ha.le,
        Real.rpow_add (by positivity), Real.rpow_one]
      field_simp
    calc ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (w x ^ 2)
        = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ∫⁻ x in ball x₀ ρ',
        ENNReal.ofReal (w x ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((2 / V) ^ (1 + γ) * a ^ γ) * G := by rw [hcinv]; gcongr
      _ ≤ ENNReal.ofReal (((2 / V) ^ (1 + γ) + (2 / V) ^ γ) * a ^ γ) *
            (G + ENNReal.ofReal ((ρ - ρ') ^ (-(2 * s))) * I) := by
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_self_add
      _ = _ := by rw [hAγ, ENNReal.ofReal_mul (by positivity), mul_assoc]
  · -- large `A`: `1 ≤ (2/V)^γ a^γ (ρ − ρ')^{−2s}`
    have hρ0 : 0 < ρ - ρ' := by linarith
    have hone : 1 ≤ (2 / V) ^ γ * a ^ γ * (ρ - ρ') ^ (-(2 * s)) := by
      have h1 : (ρ - ρ') ^ (2 * s) ≤ (2 / V) ^ γ * a ^ γ := by
        rw [← Real.mul_rpow (by positivity) ha.le, show 2 / V * a = 2 * a / V by ring, ← hR2s]
        exact Real.rpow_le_rpow hρ0.le hRρ.le (by positivity)
      rw [Real.rpow_neg hρ0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact h1
    calc ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (w x ^ 2) ≤ I := hmono
      _ ≤ ENNReal.ofReal ((2 / V) ^ γ * a ^ γ * (ρ - ρ') ^ (-(2 * s))) * I :=
          le_mul_of_one_le_left (by positivity) (by simpa using ENNReal.ofReal_le_ofReal hone)
      _ ≤ ENNReal.ofReal (((2 / V) ^ (1 + γ) + (2 / V) ^ γ) * a ^ γ) *
            (ENNReal.ofReal ((ρ - ρ') ^ (-(2 * s))) * I) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          have : 0 ≤ (2 / V) ^ (1 + γ) := by positivity
          nlinarith [Real.rpow_nonneg ha.le γ, Real.rpow_nonneg hρ0.le (-(2 * s)),
            mul_nonneg (mul_nonneg this (Real.rpow_nonneg ha.le γ))
              (Real.rpow_nonneg hρ0.le (-(2 * s)))]
      _ ≤ ENNReal.ofReal (((2 / V) ^ (1 + γ) + (2 / V) ^ γ) * a ^ γ) *
            (G + ENNReal.ofReal ((ρ - ρ') ^ (-(2 * s))) * I) := by gcongr; exact le_add_self
      _ = _ := by rw [hAγ, ENNReal.ofReal_mul (by positivity), mul_assoc]

end EllipticRegularity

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

/-- **Nonlocal Poincaré bound**: the energy controls `∫ w²` on `B_ρ'(x₀)` if `w = 0` on
`B_ρ(x₀) ∖ A` and the balls of radius `R ≤ ρ − ρ'` have twice the measure of `A`. -/
private theorem mul_setLIntegral_sq_le {s : ℝ} (hs : 0 ≤ s) {w : E → ℝ} {A : Set E}
    (hA : MeasurableSet A) (hAt : volume A ≠ ⊤) {x₀ : E} {ρ' ρ R : ℝ} (hρ : ρ' ≤ ρ)
    (hR : R ≤ ρ - ρ') (hw : ∀ y ∈ ball x₀ ρ, y ∉ A → w y = 0)
    (hV : ∀ x : E, volume (ball x R) = 2 * volume A) :
    ENNReal.ofReal (R ^ (-((d : ℝ) + 2 * s))) * volume A *
        ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (w x ^ 2) ≤
      ∫⁻ x in ball x₀ ρ, ∫⁻ y in ball x₀ ρ, K s w x y := by
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt)]
  refine (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans
    (lintegral_mono_set (ball_subset_ball hρ))
  by_cases hxA : x ∈ A
  · have h : volume A ≤ volume (ball x R \ A) := by
      refine le_trans ?_ le_measure_sdiff
      rw [hV, two_mul, ENNReal.add_sub_cancel_right hAt]
    refine le_trans ?_ (inner_lower_bound hs hA hw hxA
      (ball_subset_ball' (by linarith [mem_ball.1 hx])))
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm, ← mul_assoc]
    gcongr
  · simp [hw x (ball_subset_ball hρ hx) hxA]

/-- **Local fractional Faber–Krahn inequality.** -/
theorem exists_faberKrahn (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {ρ' ρ : ℝ}, 0 < ρ' → ρ' < ρ → ∀ (w : E → ℝ) (A : Set E),
      MeasurableSet A → A ⊆ ball x₀ ρ → (∀ y ∈ ball x₀ ρ, y ∉ A → w y = 0) →
      ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (w x ^ 2) ≤
        ENNReal.ofReal C * volume A ^ (2 * s / d) *
          ((∫⁻ x in ball x₀ ρ, ∫⁻ y in ball x₀ ρ, K s w x y) +
            ENNReal.ofReal ((ρ - ρ') ^ (-(2 * s))) * ∫⁻ x in ball x₀ ρ,
            ENNReal.ofReal (w x ^ 2)) := by
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := volume_real_ball_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set γ := 2 * s / d with hγ
  have hγ0 : 0 < γ := by positivity
  refine ⟨(2 / V) ^ (1 + γ) + (2 / V) ^ γ, by positivity, fun x₀ ρ' ρ hρ' hρρ w A hA hAρ hw ↦ ?_⟩
  have hAt : volume A ≠ ⊤ := ((measure_mono hAρ).trans_lt measure_ball_lt_top).ne
  rcases eq_or_ne (volume A) 0 with hA0 | hA0
  · rw [setLIntegral_sq_eq_zero_of_volume_eq_zero hρρ.le hw hA0]
    exact zero_le
  set a := (volume A).toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAt
  have haA : volume A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAt).symm
  set I' := ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (w x ^ 2)
  rw [show volume A ^ γ = ENNReal.ofReal (a ^ γ) by
    rw [haA, ENNReal.ofReal_rpow_of_nonneg ha.le hγ0.le], ← ENNReal.ofReal_mul (by positivity)]
  -- the radius `R` with `|B_R| = 2|A|`
  set R := (2 / V * a) ^ (1 / (d : ℝ))
  have hR : 0 < R := by positivity
  rcases le_or_gt R (ρ - ρ') with hRρ | hRρ
  · -- small `A`: the nonlocal Poincaré bound
    have hP := mul_setLIntegral_sq_le hs.le hA hAt hρρ.le hRρ hw fun x ↦ by
      rw [volume_ball_eq x hR, haA, show 2 * ENNReal.ofReal a = ENNReal.ofReal (2 * a) by
          rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat],
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd'.ne',
        Real.rpow_one]
      congr 1
      change 2 / V * a * V = 2 * a
      field_simp
    have h1 : (2 / V) ^ (1 + γ) * a ^ γ * (R ^ (-((d : ℝ) + 2 * s)) * a) = 1 := by
      have e : R ^ (-((d : ℝ) + 2 * s)) = ((2 / V * a) ^ (1 + γ))⁻¹ := by
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity), hγ]
        congr 1
        field_simp
      rw [e, Real.mul_rpow (by positivity) ha.le, Real.rpow_add ha, Real.rpow_one]
      field_simp
    calc I' = ENNReal.ofReal ((2 / V) ^ (1 + γ) * a ^ γ * (R ^ (-((d : ℝ) + 2 * s)) * a)) * I' := by
          rw [h1, ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal ((2 / V) ^ (1 + γ) * a ^ γ) *
            (ENNReal.ofReal (R ^ (-((d : ℝ) + 2 * s))) * volume A * I') := by
          rw [haA, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            mul_assoc]
      _ ≤ _ := by
          gcongr
          exacts [le_add_of_nonneg_right (by positivity), hP.trans le_self_add]
  · -- large `A`: `1 ≤ (2/V)^γ a^γ (ρ − ρ')^{−2s}`
    have hρ0 : 0 < ρ - ρ' := by linarith
    have hone : 1 ≤ (2 / V) ^ γ * a ^ γ * (ρ - ρ') ^ (-(2 * s)) := by
      rw [Real.rpow_neg hρ0.le, ← div_eq_mul_inv, one_le_div (by positivity),
        ← Real.mul_rpow (by positivity) ha.le, show γ = 1 / (d : ℝ) * (2 * s) by rw [hγ]; ring,
        Real.rpow_mul (x := 2 / V * a) (by positivity)]
      change (ρ - ρ') ^ (2 * s) ≤ R ^ (2 * s)
      gcongr
    calc I' ≤ ENNReal.ofReal ((2 / V) ^ γ * a ^ γ * (ρ - ρ') ^ (-(2 * s))) *
            ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (w x ^ 2) :=
          (lintegral_mono_set (ball_subset_ball hρρ.le)).trans
            (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 hone))
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          gcongr
          exacts [le_add_of_nonneg_left (by positivity), le_add_self]

end EllipticRegularity

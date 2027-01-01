import PDEResLib.EllipticRegularity.Elliptic.Energy.Setting
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import Mathlib.MeasureTheory.Integral.Average

/-!
# Local boundedness for abstract De Giorgi classes (De Giorgi's first lemma)

In an energy setting `E` (`Elliptic/Energy/Setting.lean`), for `(u, g) ∈ DG⁺(B(x, R), γ)`
every level `k` gives

  `u ≤ k + C (⨍_{B(x, R)} (u − k)₊ᵖ)^{1/p}`   a.e. in `B(x, R/2)`,

with `C` depending only on the constants of `E` and on `γ` (`ae_le_add_of_memDGPlus`); for
`u ∈ DG = DG⁺ ∩ DG⁻` this gives `|u| ≤ C (⨍_{B(x, R)} |u|ᵖ)^{1/p}` in `B(x, R/2)`
(`ae_abs_le_of_mem_dgClass`).

Proof (De Giorgi's iteration): write `I(k, ρ) = ∫_{B_ρ} (u − k)₊ᵖ`. For `k < h` and
`R/2 ≤ ρ < r ≤ R`, the localized Sobolev inequality of `E` from `B_ρ` to `B_{(ρ+r)/2}`, the
Caccioppoli inequality from `B_{(ρ+r)/2}` to `B_r`, Chebyshev
`|B_r ∩ {u > h}| ≤ (h − k)^{−p} I(k, r)` and doubling `|B_R| ≤ C_D |B_{(ρ+r)/2}|` give

  `I(h, ρ)^{1/p} ≤ K R/(r − ρ) ((h − k)^{−p} I(k, r)/|B_R|)^{1/ν} I(k, r)^{1/p}`

(`exists_lintegral_trunc_le`). In the normalized variables `U(k, s) = (I(k, sR)/|B_R|)^{1/p}` this
is the recurrence of De Giorgi's level–radius lemma `exists_eq_zero_of_level_radius`
(`Foundations/Mechanisms/Iteration.lean`) with exponents `β = ε = p/ν`, which makes `U` vanish at
the level `k + C U(k, 1)` on the radius `1/2`.

With a source term of size `K r^β` in the Caccioppoli inequalities (`MemDGPlusSource`) the same
proof gives `u ≤ k + C ((⨍_{B(x, R)} (u − k)₊ᵖ)^{1/p} + K R^β)` in `B(x, R/2)`
(`ae_le_add_of_memDGPlusSource`), and the corresponding bound of `|u|`
(`ae_abs_le_of_mem_dgClassSource`). The theorems without a source term are the case `K = 0`.

## References

* E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli
  regolari*, Mem. Accad. Sci. Torino, 1957.
* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! ### Measure-theoretic helpers -/

/-- **Chebyshev for level sets**: `μ(S ∩ {u > h}) ≤ (h − k)^{−p} ∫_T (u − k)₊ᵖ` for `S ⊆ T`,
`k < h`, `p ≥ 0`. -/
theorem measure_inter_lt_le {u : X → ℝ} {S T : Set X} (hu : AEMeasurable u (μ.restrict T))
    {p : ℝ} (hp : 0 ≤ p) {k h : ℝ} (hkh : k < h) (hST : S ⊆ T) :
    μ (S ∩ {y | h < u y}) ≤ ENNReal.ofReal ((h - k) ^ (-p)) *
      ∫⁻ y in T, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ := by
  have hhk : 0 < h - k := sub_pos.mpr hkh
  set ε := ENNReal.ofReal ((h - k) ^ p)
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hhk p)).ne'
  have hF : AEMeasurable (fun y ↦ ENNReal.ofReal (max (u y - k) 0 ^ p)) (μ.restrict T) :=
    (((hu.sub_const k).max aemeasurable_const).pow_const p).ennreal_ofReal
  have hle : μ (S ∩ {y | h < u y}) ≤
      μ.restrict T {y | ε ≤ ENNReal.ofReal (max (u y - k) 0 ^ p)} := by
    refine le_trans (measure_mono fun y hy ↦ ?_) (Measure.le_restrict_apply T _)
    refine ⟨?_, hST hy.1⟩
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hhk.le
      (le_max_of_le_left (by linarith [show h < u y from hy.2])) hp)
  rw [Real.rpow_neg hhk.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hhk p),
    ← ENNReal.mul_le_iff_le_inv hε0 ENNReal.ofReal_ne_top]
  exact le_trans (by gcongr) (mul_meas_ge_le_lintegral₀ hF ε)

/-- Truncations of `Lᵖ` functions on sets of finite measure are in `Lᵖ`:
`∫_B (u − k)₊ᵖ ≤ 2ᵖ (∫_B |u|ᵖ + |k|ᵖ |B|) < ∞`. -/
theorem lintegral_trunc_lt_top {u : X → ℝ} {B : Set X} (hB : μ B < ⊤) {p : ℝ} (hp : 0 ≤ p)
    (hu : ∫⁻ y in B, ENNReal.ofReal (|u y| ^ p) ∂μ < ⊤) (k : ℝ) :
    ∫⁻ y in B, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ < ⊤ := by
  have hpt : ∀ y, max (u y - k) 0 ^ p ≤ 2 ^ p * (|u y| ^ p + |k| ^ p) := fun y ↦ by
    have h1 : max (u y - k) 0 ≤ 2 * max |u y| |k| := max_le (by
      linarith [le_abs_self (u y), neg_abs_le k, le_max_left |u y| |k|, le_max_right |u y| |k|])
      (by positivity)
    have h2 : max |u y| |k| ^ p ≤ |u y| ^ p + |k| ^ p := by
      rcases le_total |u y| |k| with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (u y)) p]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg k) p]
    calc max (u y - k) 0 ^ p ≤ (2 * max |u y| |k|) ^ p :=
          Real.rpow_le_rpow (le_max_right _ _) h1 hp
      _ = 2 ^ p * max |u y| |k| ^ p := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by gcongr
  calc ∫⁻ y in B, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ
      ≤ ∫⁻ y in B, ENNReal.ofReal (2 ^ p) *
          (ENNReal.ofReal (|u y| ^ p) + ENNReal.ofReal (|k| ^ p)) ∂μ :=
        lintegral_mono fun y ↦ by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt y)
    _ = ENNReal.ofReal (2 ^ p) * (∫⁻ y in B, ENNReal.ofReal (|u y| ^ p) ∂μ +
          ENNReal.ofReal (|k| ^ p) * μ B) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
          setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨hu, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB⟩)

variable (E : EnergySetting X μ)

/-! ### The recurrence -/

/-- **One step of De Giorgi's iteration** in an energy setting, with a source term: for `(u, g)`
satisfying `MemDGPlusSource` on `B(x, R)`, `k < h` and `R/2 ≤ ρ < r ≤ R`, with
`I(k, r) = ∫_{B_r} (u − k)₊ᵖ` and `X = (h − k)^{−p} I(k, r)/|B_R|`,
`I(h, ρ)^{1/p} ≤ C R/(r − ρ) X^{1/ν} (I(k, r)^{1/p} + K R^β |B_R|^{1/p} X^{(1−τ)/p})`. -/
theorem exists_lintegral_trunc_le {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K β τ : ℝ, 0 ≤ K → 0 ≤ β → 0 ≤ τ → τ ≤ 1 → ∀ x R, 0 < R →
      ∀ u g, (u, g) ∈ E.adm x R → MemDGPlusSource E γ K β τ x R u g →
      ∀ k h ρ r : ℝ, k < h → R / 2 ≤ ρ → ρ < r → r ≤ R →
        (∫⁻ y in E.ball x ρ, ENNReal.ofReal (max (u y - h) 0 ^ E.p) ∂μ) ^ (1 / E.p) ≤
          ENNReal.ofReal (C * R / (r - ρ)) *
            (ENNReal.ofReal ((h - k) ^ (-E.p)) *
              (∫⁻ y in E.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ) /
                μ (E.ball x R)) ^ (1 / E.nu) *
            ((∫⁻ y in E.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ) ^ (1 / E.p) +
              ENNReal.ofReal (K * R ^ β) * (μ (E.ball x R) ^ (1 / E.p) *
                (ENNReal.ofReal ((h - k) ^ (-E.p)) *
                  (∫⁻ y in E.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ) /
                    μ (E.ball x R)) ^ ((1 - τ) / E.p))) := by
  have hp0 : 0 < E.p := by linarith [E.one_lt_p]
  have hν0 : 0 < E.nu := by linarith [E.one_le_nu]
  set S₁ := max E.sobolevConst 1
  set D₁ := max E.doublingConst 1
  have hS₁ : 0 < S₁ := lt_max_of_lt_right one_pos
  have hD₁ : 0 < D₁ := lt_max_of_lt_right one_pos
  set C := S₁ * D₁ ^ (1 / E.nu) * (2 * (γ ^ (1 / E.p) + 1) + D₁) with hC
  have hS₁1 : 1 ≤ S₁ := le_max_right _ _
  have hD₁1 : 1 ≤ D₁ := le_max_right _ _
  have hC1 : 1 ≤ C := by
    have h1 : 1 ≤ D₁ ^ (1 / E.nu) := Real.one_le_rpow hD₁1 (by positivity)
    have h2 : 1 ≤ 2 * (γ ^ (1 / E.p) + 1) + D₁ := by
      linarith [Real.rpow_nonneg hγ (1 / E.p)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS₁1 h1) h2
  refine ⟨C, hC1, ?_⟩
  intro K β τ hK hβ hτ hτ1 x R hR u g hadm hDG k h ρ r hkh hρ hρr hrR
  set p := E.p
  set I : ℝ → ℝ → ℝ≥0∞ := fun k ρ ↦ ∫⁻ y in E.ball x ρ, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ
    with hI
  have hIk : ∀ ρ, I h ρ ≤ I k ρ := fun ρ ↦ lintegral_mono fun y ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (by linarith) le_rfl) hp0.le)
  have hIρ : ∀ k ρ ρ', ρ ≤ ρ' → I k ρ ≤ I k ρ' := fun k ρ ρ' h ↦
    lintegral_mono_set (E.ball_mono x h)
  have hR2 : 0 < R / 2 := by positivity
  have hρ0 : 0 < ρ := by linarith
  set ρ' := (ρ + r) / 2 with hρ'
  have hρρ' : ρ < ρ' := by linarith
  have hρ'r : ρ' < r := by linarith
  have hrρ : 0 < r - ρ := by linarith
  -- (i) the localized Sobolev inequality from `B_ρ` to `B_{ρ'}` at the level `h`
  have hadm' : (u, g) ∈ E.adm x ρ' :=
    E.adm_restrict x R x ρ' (by linarith) (E.ball_mono x (by linarith)) hadm
  have hsob := E.sobolev x ρ' (by linarith) (u, g) hadm' ρ hρ0 hρρ' h
  dsimp only at hsob
  -- (ii) Chebyshev and doubling for the measure ratio
  have hfst : AEMeasurable u (μ.restrict (E.ball x r)) :=
    (E.aemeasurable_fst x R (u, g) hadm).mono_measure
      (Measure.restrict_mono (E.ball_mono x hrR) le_rfl)
  have hcheb := measure_inter_lt_le hfst hp0.le hkh (E.ball_mono x hρ'r.le)
  have hρ'0 : μ (E.ball x ρ') ≠ 0 := (E.measure_ball_pos x ρ' (by linarith)).ne'
  have hρ't : μ (E.ball x ρ') ≠ ⊤ := (E.measure_ball_lt_top x ρ').ne
  have hdoub : μ (E.ball x R) ≤ ENNReal.ofReal D₁ * μ (E.ball x ρ') := by
    calc μ (E.ball x R) = μ (E.ball x (2 * (R / 2))) := by rw [mul_div_cancel₀ _ two_ne_zero]
      _ ≤ ENNReal.ofReal E.doublingConst * μ (E.ball x (R / 2)) :=
          E.measure_ball_two_mul_le x _ hR2
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          (measure_mono (E.ball_mono x (by linarith)))
  set X₀ := ENNReal.ofReal ((h - k) ^ (-p)) * I k r
  have hratio : μ (E.ball x ρ' ∩ {y | h < u y}) / μ (E.ball x ρ') ≤
      ENNReal.ofReal D₁ * X₀ / μ (E.ball x R) := by
    calc μ (E.ball x ρ' ∩ {y | h < u y}) / μ (E.ball x ρ') ≤ X₀ / μ (E.ball x ρ') :=
          ENNReal.div_le_div_right hcheb _
      _ = ENNReal.ofReal D₁ * X₀ / (ENNReal.ofReal D₁ * μ (E.ball x ρ')) :=
          (ENNReal.mul_div_mul_left _ _ (by simpa using hD₁) ENNReal.ofReal_ne_top).symm
      _ ≤ _ := ENNReal.div_le_div_left hdoub _
  have hratio' : (μ (E.ball x ρ' ∩ {y | h < u y}) / μ (E.ball x ρ')) ^ (1 / E.nu) ≤
      ENNReal.ofReal (D₁ ^ (1 / E.nu)) * (X₀ / μ (E.ball x R)) ^ (1 / E.nu) := by
    refine (ENNReal.rpow_le_rpow hratio (by positivity)).trans_eq ?_
    rw [mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hD₁.le (by positivity)]
  -- (iii) the Caccioppoli inequality from `B_{ρ'}` to `B_r`, with the source term
  set b := μ (E.ball x R)
  set I₀ := I k r
  set T := ENNReal.ofReal (K * R ^ β) * (b ^ (1 / p) * (X₀ / b) ^ ((1 - τ) / p))
  have hr0 : 0 < r := by linarith
  have hcacc := hDG x r (E.ball_mono x hrR) ρ' (by linarith) hρ'r h
  have hratio₂ : μ (E.ball x r ∩ {y | h < u y}) / μ (E.ball x r) ≤ ENNReal.ofReal D₁ * X₀ / b := by
    have hdoub' : b ≤ ENNReal.ofReal D₁ * μ (E.ball x r) :=
      hdoub.trans (mul_le_mul' le_rfl (measure_mono (E.ball_mono x hρ'r.le)))
    calc μ (E.ball x r ∩ {y | h < u y}) / μ (E.ball x r) ≤ X₀ / μ (E.ball x r) :=
          ENNReal.div_le_div_right (measure_inter_lt_le hfst hp0.le hkh subset_rfl) _
      _ = ENNReal.ofReal D₁ * X₀ / (ENNReal.ofReal D₁ * μ (E.ball x r)) :=
          (ENNReal.mul_div_mul_left _ _ (by simpa using hD₁) ENNReal.ofReal_ne_top).symm
      _ ≤ _ := ENNReal.div_le_div_left hdoub' _
  have hsrc : ENNReal.ofReal ρ' * (ENNReal.ofReal ((K * r ^ β / r) ^ p) * (μ (E.ball x r) *
      (μ (E.ball x r ∩ {y | h < u y}) / μ (E.ball x r)) ^ (1 - τ))) ^ (1 / p) ≤
      ENNReal.ofReal D₁ * T := by
    have hτ' : 0 ≤ 1 - τ := by linarith
    have hDτ : D₁ ^ ((1 - τ) / p) ≤ D₁ := by
      refine (Real.rpow_le_rpow_of_exponent_le hD₁1 ?_).trans_eq (Real.rpow_one _)
      rw [div_le_one hp0]
      linarith [E.one_lt_p]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div p,
      Real.rpow_rpow_inv (by positivity) hp0.ne', ← ENNReal.rpow_mul, ← div_eq_mul_inv,
      ← one_div p, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
    calc _ ≤ ENNReal.ofReal (K * R ^ β) * (b ^ (1 / p) *
          (ENNReal.ofReal D₁ * X₀ / b) ^ ((1 - τ) / p)) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul'
            (ENNReal.rpow_le_rpow (measure_mono (E.ball_mono x hrR)) (by positivity))
            (ENNReal.rpow_le_rpow hratio₂ (by positivity)))
          calc ρ' * (K * r ^ β / r) ≤ r * (K * r ^ β / r) := by gcongr
            _ = K * r ^ β := by field_simp
            _ ≤ K * R ^ β := by gcongr
      _ = ENNReal.ofReal (D₁ ^ ((1 - τ) / p)) * T := by
          rw [mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hD₁.le (by positivity)]
          ring
      _ ≤ ENNReal.ofReal D₁ * T := by gcongr
  have hG : ENNReal.ofReal ρ' *
      (∫⁻ y in E.ball x ρ' ∩ {y | h < u y}, ENNReal.ofReal (g y ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (R * (γ ^ (1 / p) * (2 / (r - ρ)))) * I₀ ^ (1 / p) +
        ENNReal.ofReal D₁ * T := by
    refine (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow hcacc (by positivity)).trans
      (ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
        ((div_le_one hp0).2 E.one_lt_p.le)))).trans ?_
    rw [mul_add]
    refine add_le_add ?_ hsrc
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hγ (by positivity), ← Real.rpow_mul (by linarith),
      show -p * (1 / p) = -1 by field_simp, Real.rpow_neg_one,
      show r - ρ' = (r - ρ) / 2 by rw [hρ']; ring, inv_div, ← mul_assoc,
      ← ENNReal.ofReal_mul (by linarith)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.rpow_le_rpow (hIk r) (by positivity))
    gcongr
    linarith
  have hN : ENNReal.ofReal (ρ' / (ρ' - ρ)) * I h ρ' ^ (1 / p) ≤
      ENNReal.ofReal (R * (2 / (r - ρ))) * I₀ ^ (1 / p) := by
    gcongr ENNReal.ofReal ?_ * ?_
    · rw [show ρ' - ρ = (r - ρ) / 2 by rw [hρ']; ring, div_div_eq_mul_div, mul_div_assoc]
      gcongr
      linarith
    · exact ENNReal.rpow_le_rpow ((hIρ h ρ' r hρ'r.le).trans (hIk r)) (by positivity)
  have hbracket : ENNReal.ofReal ρ' *
        (∫⁻ y in E.ball x ρ' ∩ {y | h < u y}, ENNReal.ofReal (g y ^ p) ∂μ) ^ (1 / p) +
      ENNReal.ofReal (ρ' / (ρ' - ρ)) * I h ρ' ^ (1 / p) ≤
      ENNReal.ofReal ((2 * (γ ^ (1 / p) + 1) + D₁) * R / (r - ρ)) * (I₀ ^ (1 / p) + T) := by
    have hR1 : 1 ≤ R / (r - ρ) := (one_le_div hrρ).2 (by linarith)
    have hγ' : 0 ≤ γ ^ (1 / p) := Real.rpow_nonneg hγ _
    calc _ ≤ (ENNReal.ofReal (R * (γ ^ (1 / p) * (2 / (r - ρ)))) * I₀ ^ (1 / p) +
          ENNReal.ofReal D₁ * T) + ENNReal.ofReal (R * (2 / (r - ρ))) * I₀ ^ (1 / p) :=
          add_le_add hG hN
      _ = ENNReal.ofReal (2 * (γ ^ (1 / p) + 1) * (R / (r - ρ))) * I₀ ^ (1 / p) +
          ENNReal.ofReal D₁ * T := by
          rw [add_right_comm, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 3
          field_simp
      _ ≤ _ := by
          rw [mul_add (ENNReal.ofReal _), mul_div_assoc]
          refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
            (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) <;> nlinarith
  -- assembling
  calc I h ρ ^ (1 / p)
      ≤ ENNReal.ofReal E.sobolevConst *
          (μ (E.ball x ρ' ∩ {y | h < u y}) / μ (E.ball x ρ')) ^ (1 / E.nu) *
          (ENNReal.ofReal ρ' *
            (∫⁻ y in E.ball x ρ' ∩ {y | h < u y}, ENNReal.ofReal (g y ^ p) ∂μ) ^ (1 / p) +
            ENNReal.ofReal (ρ' / (ρ' - ρ)) * I h ρ' ^ (1 / p)) := hsob
    _ ≤ ENNReal.ofReal S₁ * (ENNReal.ofReal (D₁ ^ (1 / E.nu)) * (X₀ / b) ^ (1 / E.nu)) *
          (ENNReal.ofReal ((2 * (γ ^ (1 / p) + 1) + D₁) * R / (r - ρ)) * (I₀ ^ (1 / p) + T)) := by
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal (S₁ * D₁ ^ (1 / E.nu) * ((2 * (γ ^ (1 / p) + 1) + D₁) * R / (r - ρ))) *
          (X₀ / b) ^ (1 / E.nu) * (I₀ ^ (1 / p) + T) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hS₁.le]
        ring
    _ = _ := by
        congr 3
        rw [hC]
        ring

/-! ### Local boundedness -/

/-- The arithmetic of the normalized recurrence: with `z = w/t`, `0 < t ≤ 1`, the two terms
`zᵃ w` and `zᵃ z^{1−τ}` are bounded by `z^{1+ε}`, `ε = a − τ`, up to the factor `2 c`, `c ≥ 1`. -/
private theorem recurrence_arith {a τ c w w' t η : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτa : τ < a)
    (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 < t) (ht1 : t ≤ 1) (hη1 : η ≤ 1) (hw' : w' ≤ w)
    (h : w' ≤ c * (w / t) ^ a * (w + η * (w / t) ^ (1 - τ))) :
    w' ≤ 2 * c * t ^ (-(1 + (a - τ))) * w ^ (1 + (a - τ)) := by
  set z := w / t with hz
  have hz0 : 0 ≤ z := by positivity
  have hwz : w ≤ z := by
    rw [hz, le_div_iff₀ ht]
    nlinarith
  have hzp : t ^ (-(1 + (a - τ))) * w ^ (1 + (a - τ)) = z ^ (1 + (a - τ)) := by
    rw [hz, Real.div_rpow hw ht.le, Real.rpow_neg ht.le]
    ring
  rw [mul_assoc, hzp]
  have hzε : 0 ≤ z ^ (1 + (a - τ)) := Real.rpow_nonneg hz0 _
  rcases le_total z 1 with h1 | h1
  · have e1 : z ^ a * z ≤ z ^ (1 + (a - τ)) := by
      rw [← Real.rpow_add_one' hz0 (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_ge_of_imp hz0 h1 (by linarith) (by intro _ _; linarith)
    have e2 : z ^ a * z ^ (1 - τ) = z ^ (1 + (a - τ)) := by
      rw [← Real.rpow_add_of_nonneg hz0 (by linarith) (by linarith)]
      congr 1
      ring
    have e3 : 0 ≤ z ^ a := Real.rpow_nonneg hz0 _
    have e4 : 0 ≤ z ^ (1 - τ) := Real.rpow_nonneg hz0 _
    calc w' ≤ c * z ^ a * (w + η * z ^ (1 - τ)) := h
      _ ≤ c * z ^ a * (z + 1 * z ^ (1 - τ)) := by gcongr
      _ = c * (z ^ a * z + z ^ a * z ^ (1 - τ)) := by ring
      _ ≤ c * (z ^ (1 + (a - τ)) + z ^ (1 + (a - τ))) := by rw [e2]; gcongr
      _ = 2 * c * z ^ (1 + (a - τ)) := by ring
  · have e1 : z ≤ z ^ (1 + (a - τ)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (1 : ℝ) ≤ 1 + (a - τ))
    nlinarith

/-- **Local boundedness for `DG⁺` with a source term, at a given height**: if `L > 0` is at least
`K R^β` and at least a fixed multiple of `(⨍_{B(x, R)} (u − k)₊ᵖ)^{1/p}`, then `u ≤ k + L` in
`B(x, R/2)`. -/
private theorem ae_le_add_of_source_aux {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτν : τ < E.p / E.nu) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ x R, 0 < R → ∀ u g, (u, g) ∈ E.adm x R →
      MemDGPlusSource E γ K β τ x R u g → ∀ k L : ℝ, 0 < L → K * R ^ β ≤ L →
      ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (u y' - k) 0 ^ E.p) ∂μ) ^ (1 / E.p)).toReal ≤
        δ * L → ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)), u y ≤ k + L := by
  obtain ⟨C, hC, hrec⟩ := exists_lintegral_trunc_le E hγ
  have hp0 : 0 < E.p := by linarith [E.one_lt_p]
  have hν0 : 0 < E.nu := by linarith [E.one_le_nu]
  set p := E.p
  set a := p / E.nu with ha_def
  set ε := a - τ with hε_def
  have hε : 0 < ε := sub_pos.2 hτν
  have ha : 0 < a := by linarith
  obtain ⟨C', hC', hlev⟩ := exists_eq_zero_of_level_radius_of_le (C := 2 * C) (γ := 1)
    (β := 1 + ε) (ε := ε) (by linarith) zero_le_one (by linarith) hε
  refine ⟨(C' ^ ((1 + ε) / ε))⁻¹, by positivity, ?_⟩
  intro K β hK hβ x R hR u g hadm hDG k₀ L hL hKL hU₀
  set b := μ (E.ball x R)
  have hb0 : b ≠ 0 := (E.measure_ball_pos x R hR).ne'
  have hbt : b ≠ ⊤ := (E.measure_ball_lt_top x R).ne
  set I : ℝ → ℝ → ℝ≥0∞ := fun k ρ ↦ ∫⁻ y in E.ball x ρ, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ
    with hI
  have hIt : ∀ k, I k R ≠ ⊤ := fun k ↦
    (lintegral_trunc_lt_top (E.measure_ball_lt_top x R) hp0.le
      (E.lintegral_lt_top x R (u, g) hadm) k).ne
  -- the normalized quantity `J(k, s) = (I(k, s̃ R)/|B_R|)^{1/p}`, `s̃ = min s 1`
  set J : ℝ → ℝ → ℝ≥0∞ := fun k s ↦ (I k (min s 1 * R) / b) ^ (1 / p) with hJ
  have hJt : ∀ k s, J k s ≠ ⊤ := fun k s ↦
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.div_ne_top (ne_top_of_le_ne_top (hIt k)
      (lintegral_mono_set (E.ball_mono x (by nlinarith [min_le_right s 1])))) hb0)
  have hJk : ∀ s k k', k ≤ k' → J k' s ≤ J k s := fun s k k' hkk' ↦ ENNReal.rpow_le_rpow
    (ENNReal.div_le_div_right (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (le_max_right _ _) (max_le_max (by linarith) le_rfl) hp0.le)) _)
    (by positivity)
  have hJs : ∀ k s s', s ≤ s' → J k s ≤ J k s' := fun k s s' hss' ↦ ENNReal.rpow_le_rpow
    (ENNReal.div_le_div_right (lintegral_mono_set (E.ball_mono x
      (mul_le_mul_of_nonneg_right (min_le_min_right 1 hss') hR.le))) _) (by positivity)
  -- one step for `J`
  have hrec' : ∀ k h s s', k < h → 1 / 2 ≤ s → s < s' → s' ≤ 1 →
      (J h s).toReal ≤ C / (s' - s) * ((J k s').toReal / (h - k)) ^ a *
        ((J k s').toReal + K * R ^ β * ((J k s').toReal / (h - k)) ^ (1 - τ)) := by
    intro k h s s' hkh hs hss' hs'
    have hhk : 0 < h - k := sub_pos.2 hkh
    have hs1 : min s 1 = s := min_eq_left (by linarith)
    have hs'1 : min s' 1 = s' := min_eq_left hs'
    have hstep := hrec K β τ hK hβ hτ hτ1 x R hR u g hadm hDG k h (s * R) (s' * R) hkh
      (by nlinarith) (by nlinarith) (by nlinarith)
    set i := I k (s' * R)
    set Z := ENNReal.ofReal (h - k)⁻¹ * J k s' with hZ
    have hZp : ENNReal.ofReal ((h - k) ^ (-p)) * i / b = Z ^ p := by
      rw [hZ, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg
        (by positivity) hp0.le, Real.inv_rpow hhk.le, ← Real.rpow_neg hhk.le, hJ]
      dsimp only
      rw [hs'1, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_div_assoc]
    have hZt : Z ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hJt k s')
    have hJle : J h s ≤ ENNReal.ofReal (C / (s' - s)) * Z ^ a *
        (J k s' + ENNReal.ofReal (K * R ^ β) * Z ^ (1 - τ)) := by
      have e1 : ENNReal.ofReal (C * R / (s' * R - s * R)) = ENNReal.ofReal (C / (s' - s)) := by
        congr 1; rw [← sub_mul, mul_div_mul_right _ _ hR.ne']
      have hbp : b ^ (1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hbt).ne'
      have hbp' : b ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hbt
      rw [e1, hZp, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div,
        mul_div_cancel₀ _ hp0.ne'] at hstep
      calc J h s = I h (s * R) ^ (1 / p) / b ^ (1 / p) := by
            simp only [hJ, hs1]; rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
        _ ≤ ENNReal.ofReal (C / (s' - s)) * Z ^ a * (i ^ (1 / p) +
              ENNReal.ofReal (K * R ^ β) * (b ^ (1 / p) * Z ^ (1 - τ))) / b ^ (1 / p) :=
            ENNReal.div_le_div_right hstep _
        _ = ENNReal.ofReal (C / (s' - s)) * Z ^ a * (i ^ (1 / p) / b ^ (1 / p) +
              b ^ (1 / p) * (ENNReal.ofReal (K * R ^ β) * Z ^ (1 - τ)) / b ^ (1 / p)) := by
            rw [mul_div_assoc, ENNReal.add_div, mul_left_comm (ENNReal.ofReal (K * R ^ β))]
        _ = _ := by
            rw [mul_comm (b ^ (1 / p)), mul_div_assoc _ (b ^ (1 / p)), ENNReal.div_self hbp hbp',
              mul_one, hJ]
            dsimp only
            rw [hs'1, ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
    have hZa : Z ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le hZt
    have hZτ : ENNReal.ofReal (K * R ^ β) * Z ^ (1 - τ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hZt)
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZa)
      (ENNReal.add_ne_top.2 ⟨hJt k s', hZτ⟩)) hJle).trans_eq ?_
    have hZr : Z.toReal = (J k s').toReal / (h - k) := by
      rw [hZ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (hJt k s') hZτ,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow Z a, ← ENNReal.toReal_rpow Z (1 - τ), hZr,
      ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith)),
      ENNReal.toReal_ofReal (by positivity)]
  -- normalize the levels: `W(k, s) = U(k₀ + k L, s)/L`
  set W : ℝ → ℝ → ℝ := fun k s ↦ (J (k₀ + k * L) s).toReal / L with hW
  have hW0 : ∀ k s, 0 ≤ W k s := fun k s ↦ div_nonneg ENNReal.toReal_nonneg hL.le
  have hWk : ∀ s, Antitone fun k ↦ W k s := fun s k k' hkk' ↦
    div_le_div_of_nonneg_right (ENNReal.toReal_mono (hJt _ _) (hJk _ _ _ (by nlinarith))) hL.le
  have hWs : ∀ k, Monotone (W k) := fun k s s' hss' ↦
    div_le_div_of_nonneg_right (ENNReal.toReal_mono (hJt _ _) (hJs _ _ _ hss')) hL.le
  have hzero := hlev W 0 1 1 one_pos one_pos hW0 hWk hWs (fun k h s s' _ hkh hh hs hss' hs' ↦ by
    have ht : 0 < h - k := sub_pos.2 hkh
    have hss : 0 < s' - s := sub_pos.2 hss'
    have h1 := hrec' (k₀ + k * L) (k₀ + h * L) s s' (by nlinarith) (by linarith) hss' hs'
    have e1 : (J (k₀ + k * L) s').toReal / (k₀ + h * L - (k₀ + k * L)) = W k s' / (h - k) := by
      simp only [hW]
      rw [div_div]
      congr 1
      ring
    rw [e1] at h1
    have h2 : W h s ≤ C / (s' - s) * (W k s' / (h - k)) ^ a *
        (W k s' + K * R ^ β / L * (W k s' / (h - k)) ^ (1 - τ)) := by
      refine (div_le_div_of_nonneg_right h1 hL.le).trans_eq ?_
      simp only [hW]
      ring
    have h3 := recurrence_arith hτ hτ1 hτν
      ((one_le_div hss).2 (by linarith)) (hW0 k s') ht (by linarith) ((div_le_one hL).2 hKL)
      ((hWk s hkh.le).trans (hWs k hss'.le)) h2
    refine h3.trans_eq ?_
    rw [Real.rpow_neg_one]
    ring) (by
    have h1 : W 0 1 ≤ (C' ^ ((1 + ε) / ε))⁻¹ := by
      simp only [hW, hJ, hI]
      rw [zero_mul, add_zero, min_self, one_mul, div_le_iff₀ hL, ← setLAverage_eq]
      exact hU₀
    have h2 : W 0 1 ^ (ε / (1 + ε)) ≤ C'⁻¹ := by
      refine (Real.rpow_le_rpow (hW0 _ _) h1 (by positivity)).trans_eq ?_
      rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hC'.le,
        div_mul_div_cancel₀ hε.ne', div_self (by linarith), Real.rpow_one]
    rw [Real.one_rpow, mul_one]
    exact (mul_le_mul_of_nonneg_left h2 hC'.le).trans_eq (mul_inv_cancel₀ hC'.ne'))
  -- `W(1, 1/2) = 0` means `u ≤ k₀ + L` a.e. on `B_{R/2}`
  have hJ0 : J (k₀ + L) (1 / 2) = 0 := by
    simp only [hW, zero_add, one_mul, div_eq_zero_iff, hL.ne', or_false] at hzero
    exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (hJt _ _)
  have hI0 : I (k₀ + L) (R / 2) = 0 := by
    simp only [hJ, ENNReal.rpow_eq_zero_iff, ENNReal.div_eq_zero_iff] at hJ0
    rcases hJ0 with ⟨h0 | h0, -⟩ | ⟨h0, -⟩
    · rwa [min_eq_left (by norm_num), one_div_mul_eq_div] at h0
    · exact absurd h0 hbt
    · exact absurd h0 (ENNReal.div_ne_top (ne_top_of_le_ne_top (hIt _)
        (lintegral_mono_set (E.ball_mono x (by nlinarith [min_le_right (1 / 2 : ℝ) 1])))) hb0)
  have hfst : AEMeasurable u (μ.restrict (E.ball x (R / 2))) :=
    (E.aemeasurable_fst x R (u, g) hadm).mono_measure
      (Measure.restrict_mono (E.ball_mono x (by linarith)) le_rfl)
  have hae := (lintegral_eq_zero_iff' ((((hfst.sub_const (k₀ + L)).max
    aemeasurable_const).pow_const p).ennreal_ofReal)).mp hI0
  filter_upwards [hae] with y hy
  by_contra hlt
  have hpos : 0 < max (u y - (k₀ + L)) 0 ^ p :=
    Real.rpow_pos_of_pos (lt_max_of_lt_left (by linarith)) _
  exact (ENNReal.ofReal_pos.mpr hpos).ne' hy

/-- **Local boundedness for `DG⁺` with a source term** in an energy setting:
`u ≤ k + C ((⨍_{B(x, R)} (u − k)₊ᵖ)^{1/p} + K R^β)` in `B(x, R/2)`. -/
theorem ae_le_add_of_memDGPlusSource {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτν : τ < E.p / E.nu) :
    ∃ C : ℝ, 0 < C ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ x R, 0 < R → ∀ u g, (u, g) ∈ E.adm x R →
      MemDGPlusSource E γ K β τ x R u g → ∀ k : ℝ, ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)),
        u y ≤ k + C * (((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (u y' - k) 0 ^ E.p) ∂μ) ^
          (1 / E.p)).toReal + K * R ^ β) := by
  obtain ⟨δ, hδ, h⟩ := ae_le_add_of_source_aux E hγ hτ hτ1 hτν
  refine ⟨δ⁻¹ + 1, by positivity, fun K β hK hβ x R hR u g hadm hDG k ↦ ?_⟩
  set N := ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (u y' - k) 0 ^ E.p) ∂μ) ^
    (1 / E.p)).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hKR : 0 ≤ K * R ^ β := by positivity
  set L₀ := (δ⁻¹ + 1) * (N + K * R ^ β) with hL₀
  have hδ' : 0 < δ⁻¹ := inv_pos.2 hδ
  have hL₀1 : K * R ^ β ≤ L₀ := by nlinarith [mul_nonneg hδ'.le hKR, mul_nonneg hδ'.le hN0]
  have hL₀2 : N ≤ δ * L₀ := by
    have : δ * L₀ = N + K * R ^ β + δ * (N + K * R ^ β) := by
      rw [hL₀]
      field_simp
    nlinarith [mul_nonneg hδ.le hKR, mul_nonneg hδ.le hN0]
  have hall : ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)), ∀ n : ℕ, u y ≤ k + (L₀ + 1 / ((n : ℝ) + 1)) :=
    ae_all_iff.2 fun n ↦ by
      have hn : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      refine h K β hK hβ x R hR u g hadm hDG k _ (by linarith) (by linarith) ?_
      exact hL₀2.trans (by nlinarith)
  filter_upwards [hall] with y hy
  refine ge_of_tendsto' (x := Filter.atTop) (f := fun n : ℕ ↦ k + (L₀ + 1 / ((n : ℝ) + 1))) ?_ hy
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add L₀).const_add k

/-- **Local boundedness for `DG⁺`** in an energy setting. -/
theorem ae_le_add_of_memDGPlus {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x R, 0 < R → ∀ u g, (u, g) ∈ E.adm x R → MemDGPlus E γ x R u g →
      ∀ k : ℝ, ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)),
        u y ≤ k + C * ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (u y' - k) 0 ^ E.p) ∂μ) ^
          (1 / E.p)).toReal := by
  obtain ⟨C, hC, h⟩ := ae_le_add_of_memDGPlusSource E hγ le_rfl zero_le_one
    (div_pos (by linarith [E.one_lt_p]) (by linarith [E.one_le_nu]))
  refine ⟨C, hC, fun x R hR u g hadm hDG k ↦ ?_⟩
  simpa using h 0 0 le_rfl le_rfl x R hR u g hadm (memDGPlusSource_zero_iff.2 hDG) k

/-- **Local boundedness for the De Giorgi class with a source term**:
`|u| ≤ C ((⨍_{B(x, R)} |u|ᵖ)^{1/p} + K R^β)` in `B(x, R/2)`. -/
theorem ae_abs_le_of_mem_dgClassSource {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτν : τ < E.p / E.nu) :
    ∃ C : ℝ, 0 < C ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ x R, 0 < R → ∀ u ∈ dgClassSource E γ K β τ x R,
      ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)),
        |u y| ≤ C * (((⨍⁻ y' in E.ball x R, ENNReal.ofReal (|u y'| ^ E.p) ∂μ) ^
          (1 / E.p)).toReal + K * R ^ β) := by
  obtain ⟨C, hC, h⟩ := ae_le_add_of_memDGPlusSource E hγ hτ hτ1 hτν
  refine ⟨C, hC, fun K β hK hβ x R hR u ⟨g, hadm, h₁, h₂⟩ ↦ ?_⟩
  have hp0 : 0 < E.p := by linarith [E.one_lt_p]
  set A := ⨍⁻ y' in E.ball x R, ENNReal.ofReal (|u y'| ^ E.p) ∂μ with hA_def
  have hA : A ≠ ⊤ := by
    rw [hA_def, setLAverage_eq]
    exact ENNReal.div_ne_top (E.lintegral_lt_top x R (u, g) hadm).ne
      (E.measure_ball_pos x R hR).ne'
  -- the averages of `u₊ᵖ` and `u₋ᵖ` are at most `⨍ |u|ᵖ`
  have hmono : ∀ w : X → ℝ, (∀ y, max (w y - 0) 0 ≤ |u y|) →
      ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (w y' - 0) 0 ^ E.p) ∂μ) ^ (1 / E.p)).toReal ≤
        (A ^ (1 / E.p)).toReal := fun w hw ↦ by
    refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA)
      (ENNReal.rpow_le_rpow ?_ (by positivity))
    rw [hA_def, setLAverage_eq, setLAverage_eq]
    exact ENNReal.div_le_div_right (lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _) (hw y) hp0.le)) _
  have hP := hmono u fun y ↦ max_le (by rw [sub_zero]; exact le_abs_self _) (abs_nonneg _)
  have hM := hmono (fun y ↦ -u y) fun y ↦ max_le (by rw [sub_zero]; exact neg_le_abs _)
    (abs_nonneg _)
  filter_upwards [h K β hK hβ x R hR u g hadm h₁ 0,
    h K β hK hβ x R hR (fun y ↦ -u y) g (E.adm_neg x R (u, g) hadm) h₂ 0] with y hyP hyM
  have eP := mul_le_mul_of_nonneg_left hP hC.le
  have eM := mul_le_mul_of_nonneg_left hM hC.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Local boundedness for `DG`**: `|u| ≤ C (⨍_{B(x, R)} |u|ᵖ)^{1/p}` in `B(x, R/2)`. -/
theorem ae_abs_le_of_mem_dgClass {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x R, 0 < R → ∀ u ∈ dgClass E γ x R,
      ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)),
        |u y| ≤
        C * ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (|u y'| ^ E.p) ∂μ) ^ (1 / E.p)).toReal := by
  obtain ⟨C, hC, h⟩ := ae_abs_le_of_mem_dgClassSource E hγ le_rfl zero_le_one
    (div_pos (by linarith [E.one_lt_p]) (by linarith [E.one_le_nu]))
  refine ⟨C, hC, fun x R hR u hu ↦ ?_⟩
  simpa using h 0 0 le_rfl le_rfl x R hR u (dgClassSource_zero.ge hu)

end EllipticRegularity

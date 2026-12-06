import PDEResearchLib.EllipticRegularity.Abstract.Elliptic.Energy.Setting
import PDEResearchLib.EllipticRegularity.Abstract.Iteration
import Mathlib.MeasureTheory.Integral.Average

/-!
# Local boundedness for abstract De Giorgi classes (De Giorgi's first lemma)

In an energy setting `E` (`Abstract/Elliptic/Energy/Setting.lean`), for `(u, g) ∈ DG⁺(B(x, R), γ)` every level `k`
gives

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
(`Abstract/Iteration.lean`) with exponents `β = ε = p/ν`, which makes `U` vanish at the level
`k + C U(k, 1)` on the radius `1/2`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! ### Measure-theoretic helpers -/

/-- **Chebyshev for level sets**: `μ(S ∩ {u > h}) ≤ (h − k)^{−p} ∫_T (u − k)₊ᵖ` for `S ⊆ T`,
`k < h`, `p > 0`. -/
theorem measure_inter_lt_le {u : X → ℝ} {S T : Set X} (hu : AEMeasurable u (μ.restrict T))
    {p : ℝ} (hp : 0 < p) {k h : ℝ} (hkh : k < h) (hST : S ⊆ T) :
    μ (S ∩ {y | h < u y}) ≤ ENNReal.ofReal ((h - k) ^ (-p)) *
      ∫⁻ y in T, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ := by
  have hhk : 0 < h - k := sub_pos.mpr hkh
  set ε := ENNReal.ofReal ((h - k) ^ p)
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hhk p)).ne'
  have hF : AEMeasurable (fun y => ENNReal.ofReal (max (u y - k) 0 ^ p)) (μ.restrict T) :=
    (((hu.sub_const k).max aemeasurable_const).pow_const p).ennreal_ofReal
  have hle : μ (S ∩ {y | h < u y}) ≤
      μ.restrict T {y | ε ≤ ENNReal.ofReal (max (u y - k) 0 ^ p)} := by
    refine le_trans (measure_mono fun y hy => ?_) (Measure.le_restrict_apply T _)
    refine ⟨?_, hST hy.1⟩
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hhk.le
      (le_max_of_le_left (by linarith [show h < u y from hy.2])) hp.le)
  rw [Real.rpow_neg hhk.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hhk p),
    ← ENNReal.mul_le_iff_le_inv hε0 ENNReal.ofReal_ne_top]
  exact le_trans (by gcongr) (mul_meas_ge_le_lintegral₀ hF ε)

/-- Truncations of `Lᵖ` functions on sets of finite measure are in `Lᵖ`:
`∫_B (u − k)₊ᵖ ≤ 2ᵖ (∫_B |u|ᵖ + |k|ᵖ |B|) < ∞`. -/
theorem lintegral_trunc_lt_top {u : X → ℝ} {B : Set X} (hB : μ B < ⊤) {p : ℝ} (hp : 0 < p)
    (hu : ∫⁻ y in B, ENNReal.ofReal (|u y| ^ p) ∂μ < ⊤) (k : ℝ) :
    ∫⁻ y in B, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ < ⊤ := by
  have hpt : ∀ y, max (u y - k) 0 ^ p ≤ 2 ^ p * (|u y| ^ p + |k| ^ p) := fun y => by
    have h1 : max (u y - k) 0 ≤ 2 * max |u y| |k| := max_le (by
      linarith [le_abs_self (u y), neg_abs_le k, le_max_left |u y| |k|, le_max_right |u y| |k|])
      (by positivity)
    have h2 : max |u y| |k| ^ p ≤ |u y| ^ p + |k| ^ p := by
      rcases le_total |u y| |k| with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (u y)) p]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg k) p]
    calc max (u y - k) 0 ^ p ≤ (2 * max |u y| |k|) ^ p :=
          Real.rpow_le_rpow (le_max_right _ _) h1 hp.le
      _ = 2 ^ p * max |u y| |k| ^ p := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by gcongr
  calc ∫⁻ y in B, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ
      ≤ ∫⁻ y in B, ENNReal.ofReal (2 ^ p) *
          (ENNReal.ofReal (|u y| ^ p) + ENNReal.ofReal (|k| ^ p)) ∂μ :=
        lintegral_mono fun y => by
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

/-- **One step of De Giorgi's iteration** in an energy setting: for `(u, g) ∈ DG⁺(B(x, R), γ)`,
`k < h` and `R/2 ≤ ρ < r ≤ R`, with `I(k, r) = ∫_{B_r} (u − k)₊ᵖ`,
`I(h, ρ)^{1/p} ≤ K R/(r − ρ) ((h − k)^{−p} I(k, r)/|B_R|)^{1/ν} I(k, r)^{1/p}`. -/
theorem exists_lintegral_trunc_le {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x R, 0 < R → ∀ u g, (u, g) ∈ E.adm x R → MemDGPlus E γ x R u g →
      ∀ k h ρ r : ℝ, k < h → R / 2 ≤ ρ → ρ < r → r ≤ R →
        (∫⁻ y in E.ball x ρ, ENNReal.ofReal (max (u y - h) 0 ^ E.p) ∂μ) ^ (1 / E.p) ≤
          ENNReal.ofReal (K * R / (r - ρ)) *
            (ENNReal.ofReal ((h - k) ^ (-E.p)) *
              (∫⁻ y in E.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ) /
                μ (E.ball x R)) ^ (1 / E.nu) *
            (∫⁻ y in E.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ) ^ (1 / E.p) := by
  have hp0 : 0 < E.p := by linarith [E.one_lt_p]
  have hν0 : 0 < E.nu := by linarith [E.one_le_nu]
  set S₁ := max E.sobolevConst 1
  set D₁ := max E.doublingConst 1
  have hS₁ : 0 < S₁ := lt_max_of_lt_right one_pos
  have hD₁ : 0 < D₁ := lt_max_of_lt_right one_pos
  set K := S₁ * D₁ ^ (1 / E.nu) * (2 * (γ ^ (1 / E.p) + 1)) with hK
  refine ⟨K, by positivity, ?_⟩
  intro x R hR u g hadm hDG k h ρ r hkh hρ hρr hrR
  set p := E.p
  set I : ℝ → ℝ → ℝ≥0∞ := fun k ρ => ∫⁻ y in E.ball x ρ, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ
    with hI
  have hIk : ∀ ρ, I h ρ ≤ I k ρ := fun ρ => lintegral_mono fun y =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max (by linarith) le_rfl) hp0.le)
  have hIρ : ∀ k ρ ρ', ρ ≤ ρ' → I k ρ ≤ I k ρ' := fun k ρ ρ' h =>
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
  -- (ii) the Caccioppoli inequality from `B_{ρ'}` to `B_r`
  have hcacc := hDG x r (E.ball_mono x hrR) ρ' (by linarith) hρ'r h
  have hG : (∫⁻ y in E.ball x ρ' ∩ {y | h < u y}, ENNReal.ofReal (g y ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (γ ^ (1 / p) * (2 / (r - ρ))) * I k r ^ (1 / p) := by
    refine (ENNReal.rpow_le_rpow (hcacc.trans (mul_le_mul' le_rfl (hIk r)))
      (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hγ (by positivity), ← Real.rpow_mul (by linarith),
      show -p * (1 / p) = -1 by field_simp, Real.rpow_neg_one,
      show r - ρ' = (r - ρ) / 2 by rw [hρ']; ring, inv_div]
  have hN : ENNReal.ofReal (ρ' / (ρ' - ρ)) * I h ρ' ^ (1 / p) ≤
      ENNReal.ofReal (R * (2 / (r - ρ))) * I k r ^ (1 / p) := by
    gcongr ENNReal.ofReal ?_ * ?_
    · rw [show ρ' - ρ = (r - ρ) / 2 by rw [hρ']; ring, div_div_eq_mul_div, mul_div_assoc]
      gcongr
      linarith
    · exact ENNReal.rpow_le_rpow ((hIρ h ρ' r hρ'r.le).trans (hIk r)) (by positivity)
  have hbracket : ENNReal.ofReal ρ' *
        (∫⁻ y in E.ball x ρ' ∩ {y | h < u y}, ENNReal.ofReal (g y ^ p) ∂μ) ^ (1 / p) +
      ENNReal.ofReal (ρ' / (ρ' - ρ)) * I h ρ' ^ (1 / p) ≤
      ENNReal.ofReal (2 * (γ ^ (1 / p) + 1) * R / (r - ρ)) * I k r ^ (1 / p) := by
    calc _ ≤ ENNReal.ofReal R * (ENNReal.ofReal (γ ^ (1 / p) * (2 / (r - ρ))) * I k r ^ (1 / p)) +
          ENNReal.ofReal (R * (2 / (r - ρ))) * I k r ^ (1 / p) :=
          add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hG) hN
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          field_simp
  -- (iii) Chebyshev and doubling for the measure ratio
  have hfst : AEMeasurable u (μ.restrict (E.ball x r)) :=
    (E.aemeasurable_fst x R (u, g) hadm).mono_measure
      (Measure.restrict_mono (E.ball_mono x hrR) le_rfl)
  have hcheb := measure_inter_lt_le hfst hp0 hkh (E.ball_mono x hρ'r.le)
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
  -- assembling
  calc I h ρ ^ (1 / p)
      ≤ ENNReal.ofReal E.sobolevConst *
          (μ (E.ball x ρ' ∩ {y | h < u y}) / μ (E.ball x ρ')) ^ (1 / E.nu) *
          (ENNReal.ofReal ρ' *
            (∫⁻ y in E.ball x ρ' ∩ {y | h < u y}, ENNReal.ofReal (g y ^ p) ∂μ) ^ (1 / p) +
            ENNReal.ofReal (ρ' / (ρ' - ρ)) * I h ρ' ^ (1 / p)) := hsob
    _ ≤ ENNReal.ofReal S₁ * (ENNReal.ofReal (D₁ ^ (1 / E.nu)) * (X₀ / μ (E.ball x R)) ^ (1 / E.nu)) *
          (ENNReal.ofReal (2 * (γ ^ (1 / p) + 1) * R / (r - ρ)) * I k r ^ (1 / p)) := by
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal (S₁ * D₁ ^ (1 / E.nu) * (2 * (γ ^ (1 / p) + 1) * R / (r - ρ))) *
          (X₀ / μ (E.ball x R)) ^ (1 / E.nu) * I k r ^ (1 / p) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hS₁.le]
        ring
    _ = _ := by
        congr 3
        rw [hK]
        ring

/-! ### Local boundedness -/

/-- **Local boundedness for `DG⁺`** in an energy setting. -/
theorem ae_le_add_of_memDGPlus {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x R, 0 < R → ∀ u g, (u, g) ∈ E.adm x R → MemDGPlus E γ x R u g →
      ∀ k : ℝ, ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)),
        u y ≤ k + C * ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (u y' - k) 0 ^ E.p) ∂μ) ^
          (1 / E.p)).toReal := by
  obtain ⟨K, hK, hrec⟩ := exists_lintegral_trunc_le E hγ
  have hp0 : 0 < E.p := by linarith [E.one_lt_p]
  have hν0 : 0 < E.nu := by linarith [E.one_le_nu]
  set p := E.p
  set β := p / E.nu with hβ_def
  have hβ : 0 < β := div_pos hp0 hν0
  obtain ⟨C', hC', hlev⟩ := exists_eq_zero_of_level_radius hK zero_le_one hβ hβ
  refine ⟨C', hC', ?_⟩
  intro x R hR u g hadm hDG k
  set b := μ (E.ball x R)
  have hb0 : b ≠ 0 := (E.measure_ball_pos x R hR).ne'
  have hbt : b ≠ ⊤ := (E.measure_ball_lt_top x R).ne
  set I : ℝ → ℝ → ℝ≥0∞ := fun k ρ => ∫⁻ y in E.ball x ρ, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ
    with hI
  have hIt : ∀ k, I k R ≠ ⊤ := fun k =>
    (lintegral_trunc_lt_top (E.measure_ball_lt_top x R) hp0
      (E.lintegral_lt_top x R (u, g) hadm) k).ne
  -- the normalized quantity `J(k, s) = (I(k, s̃ R)/|B_R|)^{1/p}`, `s̃ = min s 1`
  set J : ℝ → ℝ → ℝ≥0∞ := fun k s => (I k (min s 1 * R) / b) ^ (1 / p) with hJ
  have hJt : ∀ k s, J k s ≠ ⊤ := fun k s =>
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.div_ne_top (ne_top_of_le_ne_top (hIt k)
      (lintegral_mono_set (E.ball_mono x (by nlinarith [min_le_right s 1])))) hb0)
  set U : ℝ → ℝ → ℝ := fun k s => (J k s).toReal with hU
  have hrec' : ∀ k h s s', k < h → 1 / 2 ≤ s → s < s' → s' ≤ 1 →
      U h s ≤ K * (s' - s) ^ (-1 : ℝ) * (h - k) ^ (-β) * U k s' ^ (1 + β) := by
    intro k h s s' hkh hs hss' hs'
    have hs1 : min s 1 = s := min_eq_left (by linarith)
    have hs'1 : min s' 1 = s' := min_eq_left hs'
    have hstep := hrec x R hR u g hadm hDG k h (s * R) (s' * R) hkh (by nlinarith)
      (by nlinarith) (by nlinarith)
    set i := I k (s' * R)
    have hi : i ≠ ⊤ := ne_top_of_le_ne_top (hIt k) (lintegral_mono_set (E.ball_mono x (by nlinarith)))
    -- divide by `|B_R|^{1/p}`
    have hJle : J h s ≤ ENNReal.ofReal (K / (s' - s)) * ENNReal.ofReal ((h - k) ^ (-β)) *
        J k s' ^ β * J k s' := by
      have e1 : ENNReal.ofReal (K * R / (s' * R - s * R)) = ENNReal.ofReal (K / (s' - s)) := by
        congr 1; rw [← sub_mul, mul_div_mul_right _ _ hR.ne']
      have e2 : (ENNReal.ofReal ((h - k) ^ (-p)) * i / b) ^ (1 / E.nu) =
          ENNReal.ofReal ((h - k) ^ (-β)) * J k s' ^ β := by
        rw [mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul
            (by linarith), hJ]
        dsimp only
        rw [hs'1, ← ENNReal.rpow_mul]
        congr 2
        · rw [hβ_def]; ring_nf
        · rw [hβ_def]; field_simp
      calc J h s = I h (s * R) ^ (1 / p) / b ^ (1 / p) := by
            simp only [hJ, hs1]; rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
        _ ≤ ENNReal.ofReal (K / (s' - s)) * (ENNReal.ofReal ((h - k) ^ (-β)) * J k s' ^ β) *
              i ^ (1 / p) / b ^ (1 / p) := by
            rw [← e1, ← e2]; exact ENNReal.div_le_div_right hstep _
        _ = _ := by
            rw [mul_div_assoc, hJ]
            dsimp only
            rw [hs'1, ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
            ring
    refine (ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg hβ.le (hJt k s'))) (hJt k s'))
      hJle).trans_eq ?_
    simp only [hU, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (div_pos hK (by linarith : 0 < s' - s)).le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith : 0 ≤ h - k) _)]
    rw [Real.rpow_one_add' ENNReal.toReal_nonneg (by positivity), Real.rpow_neg_one,
      div_eq_mul_inv]
    ring
  have hzero := hlev U k 1 one_pos (fun _ _ => ENNReal.toReal_nonneg)
    (fun s k k' hkk' => ENNReal.toReal_mono (hJt _ _) (ENNReal.rpow_le_rpow
      (ENNReal.div_le_div_right (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (le_max_right _ _) (max_le_max (by linarith) le_rfl) hp0.le)) _)
      (by positivity)))
    (fun k s s' hss' => ENNReal.toReal_mono (hJt _ _) (ENNReal.rpow_le_rpow
      (ENNReal.div_le_div_right (lintegral_mono_set (E.ball_mono x
        (mul_le_mul_of_nonneg_right (min_le_min_right 1 hss') hR.le))) _) (by positivity)))
    (fun k h s s' hkh hs hss' hs' => hrec' k h s s' hkh (by linarith) hss' hs')
  -- `U(k + D, 1/2) = 0` means `u ≤ k + D` a.e. on `B_{R/2}`
  set D := C' * 1 ^ (-1 / β) * U k 1 ^ (β / β) with hD
  have hDeq : D = C' * ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (u y' - k) 0 ^ p) ∂μ) ^
      (1 / p)).toReal := by
    rw [hD, Real.one_rpow, mul_one, div_self hβ.ne', Real.rpow_one, setLAverage_eq, hU, hJ]
    dsimp only
    rw [min_self, one_mul]
  have hJ0 : J (k + D) (1 / 2) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (hJt _ _)
  have hI0 : I (k + D) (R / 2) = 0 := by
    simp only [hJ, ENNReal.rpow_eq_zero_iff, ENNReal.div_eq_zero_iff] at hJ0
    rcases hJ0 with ⟨h0 | h0, -⟩ | ⟨h0, -⟩
    · rwa [min_eq_left (by norm_num), one_div_mul_eq_div] at h0
    · exact absurd h0 hbt
    · exact absurd h0 (ENNReal.div_ne_top (ne_top_of_le_ne_top (hIt _)
        (lintegral_mono_set (E.ball_mono x (by nlinarith [min_le_right (1 / 2 : ℝ) 1])))) hb0)
  have hfst : AEMeasurable u (μ.restrict (E.ball x (R / 2))) :=
    (E.aemeasurable_fst x R (u, g) hadm).mono_measure
      (Measure.restrict_mono (E.ball_mono x (by linarith)) le_rfl)
  have hae := (lintegral_eq_zero_iff' ((((hfst.sub_const (k + D)).max
    aemeasurable_const).pow_const p).ennreal_ofReal)).mp hI0
  filter_upwards [hae] with y hy
  rw [← hDeq]
  by_contra hlt
  have hpos : 0 < max (u y - (k + D)) 0 ^ p :=
    Real.rpow_pos_of_pos (lt_max_of_lt_left (by linarith)) _
  exact (ENNReal.ofReal_pos.mpr hpos).ne' hy

/-- **Local boundedness for `DG`**: `|u| ≤ C (⨍_{B(x, R)} |u|ᵖ)^{1/p}` in `B(x, R/2)`. -/
theorem ae_abs_le_of_mem_dgClass {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x R, 0 < R → ∀ u ∈ dgClass E γ x R,
      ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)),
        |u y| ≤ C * ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (|u y'| ^ E.p) ∂μ) ^ (1 / E.p)).toReal := by
  obtain ⟨C, hC, h⟩ := ae_le_add_of_memDGPlus E hγ
  refine ⟨C, hC, fun x R hR u ⟨g, hadm, h₁, h₂⟩ => ?_⟩
  have hp0 : 0 < E.p := by linarith [E.one_lt_p]
  set A := ⨍⁻ y' in E.ball x R, ENNReal.ofReal (|u y'| ^ E.p) ∂μ with hA_def
  have hA : A ≠ ⊤ := by
    rw [hA_def, setLAverage_eq]
    exact ENNReal.div_ne_top (E.lintegral_lt_top x R (u, g) hadm).ne
      (E.measure_ball_pos x R hR).ne'
  -- the averages of `u₊ᵖ` and `u₋ᵖ` are at most `⨍ |u|ᵖ`
  have hmono : ∀ w : X → ℝ, (∀ y, max (w y - 0) 0 ≤ |u y|) →
      ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (w y' - 0) 0 ^ E.p) ∂μ) ^ (1 / E.p)).toReal ≤
        (A ^ (1 / E.p)).toReal := fun w hw => by
    refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA)
      (ENNReal.rpow_le_rpow ?_ (by positivity))
    rw [hA_def, setLAverage_eq, setLAverage_eq]
    exact ENNReal.div_le_div_right (lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _) (hw y) hp0.le)) _
  have hP := hmono u fun y => max_le (by rw [sub_zero]; exact le_abs_self _) (abs_nonneg _)
  have hM := hmono (fun y => -u y) fun y => max_le (by rw [sub_zero]; exact neg_le_abs _)
    (abs_nonneg _)
  filter_upwards [h x R hR u g hadm h₁ 0,
    h x R hR (fun y => -u y) g (E.adm_neg x R (u, g) hadm)
      (memDGMinus_iff_memDGPlus_neg.mp h₂) 0] with y hyP hyM
  have eP := mul_le_mul_of_nonneg_left hP hC.le
  have eM := mul_le_mul_of_nonneg_left hM hC.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end EllipticRegularity

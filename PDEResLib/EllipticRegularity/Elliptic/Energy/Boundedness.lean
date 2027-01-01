import PDEResLib.EllipticRegularity.Elliptic.Energy.Setting
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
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
is the recurrence of De Giorgi's level–radius lemma, here in the form
`exists_ae_le_of_level_radius` for superlevel integrals, with exponents `β = ε = p/ν`; it gives
`u ≤ k + C U(k, 1)` on the radius `1/2`.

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

/-- `(aᵖ x)^{1/p} = a x^{1/p}` in `[0, ∞]`, for `a ≥ 0` and `p > 0`. -/
theorem ofReal_rpow_mul_rpow_one_div {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (x : ℝ≥0∞) :
    (ENNReal.ofReal (a ^ p) * x) ^ (1 / p) = ENNReal.ofReal a * x ^ (1 / p) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg
    (by positivity) (by positivity), one_div, Real.rpow_rpow_inv ha hp.ne']

/-- `(D x)^s ≤ D x^s` in `[0, ∞]`, for `D ≥ 1` and `0 ≤ s ≤ 1`. -/
theorem mul_rpow_le_mul_rpow_of_one_le {D : ℝ≥0∞} (hD : 1 ≤ D) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (x : ℝ≥0∞) : (D * x) ^ s ≤ D * x ^ s := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs]
  gcongr
  exact (ENNReal.rpow_le_rpow_of_exponent_le hD hs1).trans_eq (ENNReal.rpow_one D)

/-- **Chebyshev for level sets**: `μ(S ∩ {u > h}) ≤ (h − k)^{−p} ∫_T (u − k)₊ᵖ` for `S ⊆ T`,
`k < h`, `p ≥ 0`. -/
theorem measure_inter_lt_le {u : X → ℝ} {S T : Set X} (hu : AEMeasurable u (μ.restrict T))
    {p : ℝ} (hp : 0 ≤ p) {k h : ℝ} (hkh : k < h) (hST : S ⊆ T) :
    μ (S ∩ {y | h < u y}) ≤ ENNReal.ofReal ((h - k) ^ (-p)) *
      ∫⁻ y in T, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ := by
  have hhk : 0 < (h - k) ^ p := Real.rpow_pos_of_pos (sub_pos.2 hkh) p
  have hF : AEMeasurable (fun y ↦ ENNReal.ofReal (max (u y - k) 0 ^ p)) (μ.restrict T) := by
    fun_prop
  rw [Real.rpow_neg (sub_pos.2 hkh).le, ENNReal.ofReal_inv_of_pos hhk,
    ← ENNReal.mul_le_iff_le_inv (by simpa using hhk) ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl ((measure_mono fun y hy ↦ ?_).trans
    (Measure.le_restrict_apply T _))).trans (mul_meas_ge_le_lintegral₀ hF _)
  refine ⟨?_, hST hy.1⟩
  have : h - k ≤ max (u y - k) 0 := le_max_of_le_left (by linarith [hy.2.out])
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith) this hp)

/-- Truncations of `Lᵖ` functions on sets of finite measure are in `Lᵖ`:
`∫_B (u − k)₊ᵖ ≤ 2ᵖ (∫_B |u|ᵖ + |k|ᵖ |B|) < ∞`. -/
theorem lintegral_trunc_lt_top {u : X → ℝ} {B : Set X} (hB : μ B < ⊤) {p : ℝ} (hp : 0 ≤ p)
    (hu : ∫⁻ y in B, ENNReal.ofReal (|u y| ^ p) ∂μ < ⊤) (k : ℝ) :
    ∫⁻ y in B, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ < ⊤ := by
  have hpt : ∀ y, max (u y - k) 0 ^ p ≤ 2 ^ p * |u y| ^ p + 2 ^ p * |k| ^ p := fun y ↦ by
    have h1 : max (u y - k) 0 ≤ 2 * max |u y| |k| := max_le (by
      linarith [le_abs_self (u y), neg_abs_le k, le_max_left |u y| |k|, le_max_right |u y| |k|])
      (by positivity)
    rw [← Real.mul_rpow zero_le_two (abs_nonneg _), ← Real.mul_rpow zero_le_two (abs_nonneg _)]
    refine (Real.rpow_le_rpow (le_max_right _ _) h1 hp).trans ?_
    rcases max_cases |u y| |k| with h | h <;> rw [h.1]
    exacts [le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)]
  refine (lintegral_mono fun y ↦ (ENNReal.ofReal_le_ofReal (hpt y)).trans
    ENNReal.ofReal_add_le).trans_lt ?_
  simp only [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p)]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_const]
  finiteness [hu.ne, hB.ne]

/-- **From the level–radius recurrence to a bound**: for an increasing family of sets `Q s`,
`1/2 ≤ s ≤ 1`, let `U(k, s) = (∫_{Q s} (u − k)₊ᵖ)^q`. If
`U(h, s) ≤ C (s' − s)^{−γ} (h − k)^{−β} U(k, s')^{1+ε}` for the levels `k₀ ≤ k < h ≤ k₀ + d` and the
radii `s < s'`, and `d ≥ C' U(k₀, 1)^{ε/β}`, then `u ≤ k₀ + d` a.e. on `Q (1/2)`. -/
theorem exists_ae_le_of_level_radius {C γ β ε p q : ℝ} (hC : 0 < C) (hγ : 0 ≤ γ) (hβ : 0 < β)
    (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ}
      {Q : ℝ → Set X} {k₀ d : ℝ}, MonotoneOn Q (Set.Icc (1 / 2) 1) →
      AEMeasurable u (μ.restrict (Q (1 / 2))) → 0 < d →
      ∫⁻ x in Q 1, ENNReal.ofReal (max (u x - k₀) 0 ^ p) ∂μ ≠ ⊤ →
      (∀ k h s s', k₀ ≤ k → k < h → h ≤ k₀ + d → 1 / 2 ≤ s → s < s' → s' ≤ 1 →
        (∫⁻ x in Q s, ENNReal.ofReal (max (u x - h) 0 ^ p) ∂μ) ^ q ≤
          ENNReal.ofReal (C * (s' - s) ^ (-γ) * (h - k) ^ (-β)) *
            ((∫⁻ x in Q s', ENNReal.ofReal (max (u x - k) 0 ^ p) ∂μ) ^ q) ^ (1 + ε)) →
      C' * ((∫⁻ x in Q 1, ENNReal.ofReal (max (u x - k₀) 0 ^ p) ∂μ) ^ q).toReal ^ (ε / β) ≤ d →
      ∀ᵐ x ∂μ.restrict (Q (1 / 2)), u x ≤ k₀ + d := by
  obtain ⟨C', hC', hlev⟩ := exists_eq_zero_of_level_radius_of_le hC hγ hβ hε
  refine ⟨C', hC', fun {X _ μ u Q k₀ d} hQ hu hd hfin hrec hinit ↦ ?_⟩
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun k s ↦ (∫⁻ x in Q s, ENNReal.ofReal (max (u x - k) 0 ^ p) ∂μ) ^ q
  -- the levels are kept above `k₀` and the radii in `[1/2, 1]`
  set σ : ℝ → ℝ := fun s ↦ max (1 / 2) (min s 1)
  have hσ : ∀ s, σ s ∈ Set.Icc (1 / 2 : ℝ) 1 := fun s ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hσ' : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, σ s = s := fun s hs ↦ by
    simp only [σ, min_eq_left hs.2, max_eq_right hs.1]
  have hΦ : ∀ k k' s s', k ≤ k' → s ≤ s' → Φ k' (σ s) ≤ Φ k (σ s') := fun k k' s s' hk hs ↦
    ENNReal.rpow_le_rpow ((lintegral_mono_set (hQ (hσ s) (hσ s') (by simp only [σ]; gcongr))).trans
      (lintegral_mono fun x ↦ by gcongr)) hq.le
  have hσ1 : σ 1 = 1 := hσ' 1 (by norm_num)
  have hΦt : ∀ k s, Φ (max k k₀) (σ s) ≠ ⊤ := fun k s ↦ by
    refine ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le hfin) (ENNReal.rpow_le_rpow
      ((lintegral_mono_set (hQ (hσ s) (by norm_num) (hσ s).2)).trans (lintegral_mono fun x ↦ ?_))
      hq.le)
    gcongr
    exact le_max_right _ _
  have h0 := hlev (fun k s ↦ (Φ (max k k₀) (σ s)).toReal) k₀ 1 d one_pos hd
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun s k k' hk ↦ ENNReal.toReal_mono (hΦt _ _) (hΦ _ _ _ _ (by gcongr) le_rfl))
    (fun k s s' hs ↦ ENNReal.toReal_mono (hΦt _ _) (hΦ _ _ _ _ le_rfl hs))
    (fun k h s s' hk hkh hh hs hss' hs' ↦ by
      have hs1 := hσ' s ⟨hs, by linarith⟩
      have hs2 := hσ' s' ⟨by linarith, hs'⟩
      have ht : Φ k s' ≠ ⊤ := by simpa only [max_eq_left hk, hs2] using hΦt k s'
      have h1 := ENNReal.toReal_mono (by finiteness) (hrec k h s s' hk hkh hh hs hss' hs')
      have h2 : 0 ≤ C * (s' - s) ^ (-γ) * (h - k) ^ (-β) := mul_nonneg (mul_nonneg hC.le
        (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2, ← ENNReal.toReal_rpow (Φ k s')] at h1
      simpa only [max_eq_left hk, max_eq_left (hk.trans hkh.le), hs1, hs2] using h1)
    (by simpa only [max_self, hσ1, Real.one_rpow, mul_one] using hinit)
  have h1 := hΦt (k₀ + d) (1 / 2)
  rw [hσ' _ (by norm_num), max_eq_left (by linarith)] at h0 h1
  have h2 := (ENNReal.rpow_eq_zero_iff_of_pos hq).1
    (((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right h1)
  rw [lintegral_eq_zero_iff' (by fun_prop)] at h2
  filter_upwards [h2] with x hx
  by_contra hlt
  have h3 : 0 < max (u x - (k₀ + d)) 0 := lt_max_of_lt_left (by linarith)
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos h3 p)).ne' hx

variable (E : EnergySetting X μ)

/-! ### The recurrence -/

/-- Doubling in the form `|B(x, R)| ≤ max(C_D, 1) |B(x, σ)|` for `σ ≥ R/2`. -/
theorem BallFamily.measure_ball_le_of_half_le (B : BallFamily X μ) (x : X) {R σ : ℝ} (hR : 0 < R)
    (hσ : R / 2 ≤ σ) :
    μ (B.ball x R) ≤ ENNReal.ofReal (max B.doublingConst 1) * μ (B.ball x σ) := by
  have := B.measure_ball_two_mul_le x (R / 2) (by positivity)
  rw [mul_div_cancel₀ _ two_ne_zero] at this
  exact this.trans (by gcongr; exacts [le_max_left _ _, B.ball_mono x hσ])

/-- **Chebyshev and doubling**: for `k < h` and `R/2 ≤ σ ≤ r`,
`|B_σ ∩ {u > h}| / |B_σ| ≤ max(C_D, 1) (h − k)^{−p} ∫_{B_r} (u − k)₊ᵖ / |B_R|`. -/
theorem BallFamily.measure_superlevel_div_le (B : BallFamily X μ) {u : X → ℝ} {x : X}
    {p k h σ r R : ℝ} (hR : 0 < R) (hu : AEMeasurable u (μ.restrict (B.ball x r))) (hp : 0 ≤ p)
    (hkh : k < h) (hσ : R / 2 ≤ σ) (hσr : σ ≤ r) :
    μ (B.ball x σ ∩ {y | h < u y}) / μ (B.ball x σ) ≤ ENNReal.ofReal (max B.doublingConst 1) *
      (ENNReal.ofReal ((h - k) ^ (-p)) * (∫⁻ y in B.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ p)
        ∂μ) / μ (B.ball x R)) := by
  set X₀ := ENNReal.ofReal ((h - k) ^ (-p)) *
    ∫⁻ y in B.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ
  refine ENNReal.div_le_of_le_mul ?_
  calc _ ≤ X₀ := measure_inter_lt_le hu hp hkh (B.ball_mono x hσr)
    _ = X₀ / μ (B.ball x R) * μ (B.ball x R) := (ENNReal.div_mul_cancel
        (B.measure_ball_pos x R hR).ne' (B.measure_ball_lt_top x R).ne).symm
    _ ≤ X₀ / μ (B.ball x R) * (ENNReal.ofReal (max B.doublingConst 1) * μ (B.ball x σ)) := by
        gcongr; exact B.measure_ball_le_of_half_le x hR hσ
    _ = _ := by ring

variable {E} in
/-- **The Caccioppoli inequality with a source term in `Lᵖ` norms**: for `(u, g)` satisfying
`MemDGPlusSource` on `B(x, R)`, `B_r ⊆ B(x, R)` and `0 < ρ < r`,
`(∫_{B_ρ ∩ {u > k}} gᵖ)^{1/p} ≤ γ^{1/p}/(r − ρ) (∫_{B_r} (u − k)₊ᵖ)^{1/p}
  + K r^{β−1} |B_r|^{1/p} (|B_r ∩ {u > k}|/|B_r|)^{(1−τ)/p}`. -/
theorem MemDGPlusSource.lintegral_rpow_one_div_le {γ K β τ R : ℝ} {x : X} {u g : X → ℝ}
    (h : MemDGPlusSource E γ K β τ x R u g) (hγ : 0 ≤ γ) (hK : 0 ≤ K) {z : X} {ρ r : ℝ}
    (hr : E.ball z r ⊆ E.ball x R) (hρ : 0 < ρ) (hρr : ρ < r) (k : ℝ) :
    (∫⁻ y in E.ball z ρ ∩ {y | k < u y}, ENNReal.ofReal (g y ^ E.p) ∂μ) ^ (1 / E.p) ≤
      ENNReal.ofReal (γ ^ (1 / E.p) / (r - ρ)) *
          (∫⁻ y in E.ball z r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ) ^ (1 / E.p) +
        ENNReal.ofReal (K * r ^ β / r) * (μ (E.ball z r) ^ (1 / E.p) *
          (μ (E.ball z r ∩ {y | k < u y}) / μ (E.ball z r)) ^ ((1 - τ) / E.p)) := by
  have hp : 0 < E.p := by linarith [E.one_lt_p]
  have hδ : 0 < r - ρ := sub_pos.2 hρr
  have hr0 : 0 < r := hρ.trans hρr
  refine (ENNReal.rpow_le_rpow (h z r hr ρ hρ hρr k) (by positivity)).trans
    ((ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ((div_le_one hp).2 E.one_lt_p.le)).trans_eq
      (congrArg₂ (· + ·) ?_ ?_))
  · rw [show γ * (r - ρ) ^ (-E.p) = (γ ^ (1 / E.p) / (r - ρ)) ^ E.p by
      rw [Real.div_rpow (by positivity) hδ.le, one_div, Real.rpow_inv_rpow hγ hp.ne',
        Real.rpow_neg hδ.le, div_eq_mul_inv], ofReal_rpow_mul_rpow_one_div (by positivity) hp]
  · rw [ofReal_rpow_mul_rpow_one_div (by positivity) hp,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div]

/-- The radius bookkeeping of the recurrence: for `R/2 ≤ ρ < r ≤ R` and `ρ' = (ρ + r)/2`, the
coefficients of the Sobolev and the Caccioppoli inequality are at most
`(2 (G + 1) + D) R/(r − ρ)`. -/
private theorem recurrence_coeff_le {G D K β ρ r R : ℝ} (hG : 0 ≤ G) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hβ : 0 ≤ β) (hρ : 0 < ρ) (hρr : ρ < r) (hrR : r ≤ R) :
    (ρ + r) / 2 * (G / (r - (ρ + r) / 2)) + (ρ + r) / 2 / ((ρ + r) / 2 - ρ) ≤
        (2 * (G + 1) + D) * (R / (r - ρ)) ∧
      (ρ + r) / 2 * (K * r ^ β / r) * D ≤ (2 * (G + 1) + D) * (R / (r - ρ)) * (K * R ^ β) := by
  have hδ : 0 < r - ρ := sub_pos.2 hρr
  have hr : 0 < r := hρ.trans hρr
  have he : 1 ≤ R / (r - ρ) := (one_le_div hδ).2 (by linarith)
  constructor
  · calc _ = 2 * (G + 1) * ((ρ + r) / 2 / (r - ρ)) := by
          rw [show r - (ρ + r) / 2 = (r - ρ) / 2 by ring,
            show (ρ + r) / 2 - ρ = (r - ρ) / 2 by ring]
          field_simp
      _ ≤ _ := mul_le_mul (by linarith) (div_le_div_of_nonneg_right (by linarith) hδ.le)
          (by positivity) (by positivity)
  · calc _ ≤ r * (K * r ^ β / r) * D := by gcongr; linarith
      _ = D * 1 * (K * r ^ β) := by field_simp
      _ ≤ _ := by gcongr; linarith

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
  have hp1 : 1 / E.p ≤ 1 := (div_le_one hp0).2 E.one_lt_p.le
  have hν0 : 0 < E.nu := by linarith [E.one_le_nu]
  have hν1 : 1 / E.nu ≤ 1 := (div_le_one hν0).2 E.one_le_nu
  set D₁ := max E.doublingConst 1
  set S₁ := max E.sobolevConst 1
  have hD₁ : 1 ≤ D₁ := le_max_right _ _
  have hS₁ : 1 ≤ S₁ := le_max_right _ _
  set G := γ ^ (1 / E.p)
  have hG0 : 0 ≤ G := by positivity
  refine ⟨S₁ * D₁ * (2 * (G + 1) + D₁), one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hS₁ hD₁) (by linarith), ?_⟩
  intro K β τ hK hβ hτ hτ1 x R hR u g hadm hDG k h ρ r hkh hρ hρr hrR
  set p := E.p
  set b := μ (E.ball x R)
  set I := ∫⁻ y in E.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ p) ∂μ
  set X₀ := ENNReal.ofReal ((h - k) ^ (-p)) * I
  have hI : ∀ σ ≤ r, ∫⁻ y in E.ball x σ, ENNReal.ofReal (max (u y - h) 0 ^ p) ∂μ ≤ I := fun σ hσ ↦
    (lintegral_mono_set (E.ball_mono x hσ)).trans (lintegral_mono fun y ↦ by gcongr)
  -- Chebyshev and doubling for the measure ratio
  have hratio : ∀ σ, R / 2 ≤ σ → σ ≤ r →
      μ (E.ball x σ ∩ {y | h < u y}) / μ (E.ball x σ) ≤ ENNReal.ofReal D₁ * (X₀ / b) :=
    fun σ ↦ E.measure_superlevel_div_le hR ((E.aemeasurable_fst x R _ hadm).mono_measure
      (Measure.restrict_mono (E.ball_mono x hrR) le_rfl)) hp0.le hkh
  -- the Sobolev inequality from `B_ρ` to `B_{ρ'}` and the Caccioppoli inequality to `B_r`
  set ρ' := (ρ + r) / 2 with hρ'
  have hδ : 0 < r - ρ := by linarith
  have hr : 0 < r := by linarith
  have hρ'0 : 0 ≤ ρ' := by linarith
  have hsob := E.sobolev x ρ' (by linarith) (u, g) (E.adm_restrict x R x ρ' (by linarith)
    (E.ball_mono x (by linarith)) hadm) ρ (by linarith) (by linarith) h
  set J := I ^ (1 / p)
  set T := b ^ (1 / p) * (X₀ / b) ^ ((1 - τ) / p)
  have hg : (∫⁻ y in E.ball x ρ' ∩ {y | h < u y}, ENNReal.ofReal (g y ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (G / (r - ρ')) * J + ENNReal.ofReal (K * r ^ β / r) *
        (ENNReal.ofReal D₁ * T) := by
    have hτp : 0 ≤ (1 - τ) / p := div_nonneg (by linarith) hp0.le
    refine (hDG.lintegral_rpow_one_div_le hγ hK (E.ball_mono x hrR) (by linarith) (by linarith)
      h).trans ?_
    rw [mul_left_comm (ENNReal.ofReal D₁)]
    gcongr
    · exact ENNReal.rpow_le_rpow (hI r le_rfl) (by positivity)
    · exact measure_mono (E.ball_mono x hrR)
    · exact (ENNReal.rpow_le_rpow (hratio r (by linarith) le_rfl) hτp).trans
        (mul_rpow_le_mul_rpow_of_one_le (by simpa using hD₁) hτp
          ((div_le_one hp0).2 (by linarith [E.one_lt_p])) _)
  obtain ⟨hc₁, hc₂⟩ := recurrence_coeff_le (D := D₁) hG0 (by positivity) hK hβ (by linarith) hρr hrR
  set e := (2 * (G + 1) + D₁) * (R / (r - ρ))
  have he : 0 ≤ e := by positivity
  calc _ ≤ ENNReal.ofReal S₁ * (ENNReal.ofReal D₁ * (X₀ / b) ^ (1 / E.nu)) *
        (ENNReal.ofReal ρ' * (ENNReal.ofReal (G / (r - ρ')) * J +
          ENNReal.ofReal (K * r ^ β / r) * (ENNReal.ofReal D₁ * T)) +
          ENNReal.ofReal (ρ' / (ρ' - ρ)) * J) := by
        refine hsob.trans ?_
        gcongr
        · exact le_max_left _ _
        · exact (ENNReal.rpow_le_rpow (hratio ρ' (by linarith) (by linarith)) (by positivity)).trans
            (mul_rpow_le_mul_rpow_of_one_le (by simpa using hD₁) (by positivity) hν1 _)
        · exact ENNReal.rpow_le_rpow (hI ρ' (by linarith)) (by positivity)
    _ = ENNReal.ofReal S₁ * ENNReal.ofReal D₁ * (X₀ / b) ^ (1 / E.nu) *
        (ENNReal.ofReal (ρ' * (G / (r - ρ')) + ρ' / (ρ' - ρ)) * J +
          ENNReal.ofReal (ρ' * (K * r ^ β / r) * D₁) * T) := by
        rw [ENNReal.ofReal_add (mul_nonneg hρ'0 (div_nonneg hG0 (by linarith)))
            (div_nonneg hρ'0 (by linarith)),
          ENNReal.ofReal_mul (p := ρ') hρ'0, ENNReal.ofReal_mul (q := D₁) (by positivity),
          ENNReal.ofReal_mul (p := ρ') hρ'0]
        ring
    _ ≤ ENNReal.ofReal S₁ * ENNReal.ofReal D₁ * (X₀ / b) ^ (1 / E.nu) *
        (ENNReal.ofReal e * J + ENNReal.ofReal (e * (K * R ^ β)) * T) := by gcongr
    _ = _ := by
        rw [show S₁ * D₁ * (2 * (G + 1) + D₁) * R / (r - ρ) = S₁ * D₁ * e by ring,
          ENNReal.ofReal_mul (p := S₁ * D₁) (by positivity),
          ENNReal.ofReal_mul (p := S₁) (by positivity), ENNReal.ofReal_mul (p := e) he]
        ring

/-! ### Local boundedness -/

/-- **One step of the iteration for averages**: `exists_lintegral_trunc_le` in terms of
`V(k, r) = (|B_R|⁻¹ ∫_{B_r} (u − k)₊ᵖ)^{1/p}`. With `Z = (h − k)⁻¹ V(k, r)`,
`V(h, ρ) ≤ C R/(r − ρ) Z^{p/ν} (V(k, r) + K R^β Z^{1−τ})`. -/
private theorem exists_average_trunc_le {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K β τ : ℝ, 0 ≤ K → 0 ≤ β → 0 ≤ τ → τ ≤ 1 → ∀ x R, 0 < R →
      ∀ u g, (u, g) ∈ E.adm x R → MemDGPlusSource E γ K β τ x R u g → ∀ V : ℝ → ℝ → ℝ≥0∞,
      (V = fun k r ↦ ((μ (E.ball x R))⁻¹ *
        ∫⁻ y in E.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ) ^ (1 / E.p)) →
      ∀ k h ρ r : ℝ, k < h → R / 2 ≤ ρ → ρ < r → r ≤ R →
        V h ρ ≤ ENNReal.ofReal (C * R / (r - ρ)) *
          (ENNReal.ofReal (h - k)⁻¹ * V k r) ^ (E.p / E.nu) *
          (V k r + ENNReal.ofReal (K * R ^ β) * (ENNReal.ofReal (h - k)⁻¹ * V k r) ^ (1 - τ)) := by
  obtain ⟨C, hC, hrec⟩ := exists_lintegral_trunc_le E hγ
  refine ⟨C, hC, fun K β τ hK hβ hτ hτ1 x R hR u g hadm hDG V hV k h ρ r hkh hρ hρr hrR ↦ ?_⟩
  have hp : 0 < E.p := by linarith [E.one_lt_p]
  have hhk : 0 < h - k := sub_pos.2 hkh
  have hstep := hrec K β τ hK hβ hτ hτ1 x R hR u g hadm hDG k h ρ r hkh hρ hρr hrR
  subst hV
  set b := μ (E.ball x R)
  set I := ∫⁻ y in E.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ
  set Z := ENNReal.ofReal (h - k)⁻¹ * (b⁻¹ * I) ^ (1 / E.p)
  have hZ : ∀ c, (ENNReal.ofReal ((h - k) ^ (-E.p)) * I / b) ^ (c / E.p) = Z ^ c := fun c ↦ by
    simp only [Z]
    rw [← ofReal_rpow_mul_rpow_one_div (by positivity) hp, ← ENNReal.rpow_mul,
      one_div_mul_eq_div, Real.inv_rpow hhk.le, ← Real.rpow_neg hhk.le, mul_div_assoc,
      ENNReal.div_eq_inv_mul]
  have hb : (b⁻¹) ^ (1 / E.p) * b ^ (1 / E.p) = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_mul_cancel
      (E.measure_ball_pos x R hR).ne' (E.measure_ball_lt_top x R).ne, ENNReal.one_rpow]
  rw [show 1 / E.nu = E.p / E.nu / E.p by field_simp, hZ, hZ] at hstep
  refine (ENNReal.mul_rpow_of_nonneg _ _ (by positivity)).trans_le
    ((mul_le_mul' le_rfl hstep).trans_eq ?_)
  change _ = _ * ((b⁻¹ * I) ^ (1 / E.p) + _ * Z ^ (1 - τ))
  conv_rhs =>
    rw [ENNReal.mul_rpow_of_nonneg _ I (by positivity), ← mul_one (ENNReal.ofReal (K * _)), ← hb]
  ring

/-- **The recurrence with a bounded source term**: if `V' ≤ V ≤ Z`, `A ≥ 1`, `N ≤ 1` and
`V' ≤ A Zᵃ (V + N Z^{1−τ})`, then `V' ≤ 2 A Z^{1+(a−τ)}`, for small and for large `Z`. -/
private theorem le_two_mul_rpow_of_recurrence {A N V V' Z : ℝ≥0∞} {a τ : ℝ} (ha : 0 ≤ a)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτa : τ ≤ a) (hA : 1 ≤ A) (hN : N ≤ 1) (hVZ : V ≤ Z)
    (hV : V' ≤ V) (h : V' ≤ A * Z ^ a * (V + N * Z ^ (1 - τ))) :
    V' ≤ 2 * A * Z ^ (1 + (a - τ)) := by
  rcases le_total Z 1 with hZ | hZ
  · calc _ ≤ A * Z ^ a * (Z ^ (1 - τ) + 1 * Z ^ (1 - τ)) := by
          refine h.trans ?_
          gcongr
          exact (hVZ.trans_eq (ENNReal.rpow_one Z).symm).trans
            (ENNReal.rpow_le_rpow_of_exponent_ge hZ (by linarith))
      _ = 2 * A * (Z ^ a * Z ^ (1 - τ)) := by ring
      _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ ha (by linarith),
            show a + (1 - τ) = 1 + (a - τ) by ring]
  · exact (hV.trans (hVZ.trans (ENNReal.le_rpow_self_of_one_le hZ (by linarith)))).trans
      (le_mul_of_one_le_left zero_le (one_le_mul_of_one_le_of_one_le one_le_two hA))

/-- **Local boundedness for `DG⁺` with a source term, normalized**: if `K R^β ≤ 1` and
`(⨍_{B(x, R)} u₊ᵖ)^{1/p}` is small, then `u ≤ 1` in `B(x, R/2)`. -/
private theorem exists_ae_le_one_of_source {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτν : τ < E.p / E.nu) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ x R, 0 < R → ∀ u g, (u, g) ∈ E.adm x R →
      MemDGPlusSource E γ K β τ x R u g → K * R ^ β ≤ 1 →
      ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (u y' - 0) 0 ^ E.p) ∂μ) ^ (1 / E.p)).toReal ≤
        δ → ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)), u y ≤ 1 := by
  obtain ⟨C, hC, hrec⟩ := exists_average_trunc_le E hγ
  have hp : 0 < E.p := by linarith [E.one_lt_p]
  have hν : 0 < E.nu := by linarith [E.one_le_nu]
  set a := E.p / E.nu
  have hε : 0 < a - τ := sub_pos.2 hτν
  obtain ⟨C', hC', hlev⟩ := exists_ae_le_of_level_radius (C := 2 * C) (γ := 1)
    (β := 1 + (a - τ)) (p := E.p) (q := 1 / E.p) (by linarith) zero_le_one (by linarith) hε hp
    (by positivity)
  obtain ⟨δ, hδ, -, hδC⟩ := exists_mul_rpow_le_of_pos (div_pos hε (by linarith : 0 < 1 + (a - τ)))
    C' one_pos one_pos
  refine ⟨δ, hδ, fun K β hK hβ x R hR u g hadm hDG hKR hU ↦ ?_⟩
  have hb0 : μ (E.ball x R) ≠ 0 := (E.measure_ball_pos x R hR).ne'
  have hbt : μ (E.ball x R) ≠ ⊤ := (E.measure_ball_lt_top x R).ne
  have key := hlev (μ := (μ (E.ball x R))⁻¹ • μ) (u := u) (Q := fun s ↦ E.ball x (s * R)) (k₀ := 0)
    (d := 1) (fun s _ s' _ h ↦ E.ball_mono x (by gcongr)) ?_ one_pos ?_ ?_ ?_
  · rw [Measure.restrict_smul, Measure.ae_ennreal_smul_measure_eq (by simpa using hbt), zero_add,
      one_div_mul_eq_div] at key
    exact key
  · rw [Measure.restrict_smul, one_div_mul_eq_div]
    exact ((E.aemeasurable_fst x R _ hadm).mono_measure
      (Measure.restrict_mono (E.ball_mono x (by linarith)) le_rfl)).smul_measure _
  · rw [Measure.restrict_smul, lintegral_smul_measure, one_mul, smul_eq_mul]
    exact ENNReal.mul_ne_top (by simpa using hb0) (lintegral_trunc_lt_top
      (E.measure_ball_lt_top x R) hp.le (E.lintegral_lt_top x R _ hadm) 0).ne
  · intro k h s s' hk hkh hh hs hss' hs'
    have hhk : 0 < h - k := sub_pos.2 hkh
    have hss : 0 < s' - s := sub_pos.2 hss'
    simp only [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    set V : ℝ → ℝ → ℝ≥0∞ := fun k r ↦ ((μ (E.ball x R))⁻¹ *
      ∫⁻ y in E.ball x r, ENNReal.ofReal (max (u y - k) 0 ^ E.p) ∂μ) ^ (1 / E.p) with hV
    have hstep := hrec K β τ hK hβ hτ hτ1 x R hR u g hadm hDG V hV k h (s * R) (s' * R) hkh
      (by nlinarith) (by nlinarith) (by nlinarith)
    set Z := ENNReal.ofReal (h - k)⁻¹ * V k (s' * R) with hZdef
    rw [show C * R / (s' * R - s * R) = C * (s' - s)⁻¹ by
      rw [← sub_mul, mul_div_mul_right _ _ hR.ne', div_eq_mul_inv]] at hstep
    have hle := le_two_mul_rpow_of_recurrence (by positivity) hτ hτ1 hτν.le
      (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hC
        ((one_le_inv₀ hss).2 (by linarith)))) (ENNReal.ofReal_le_one.2 hKR)
      (le_mul_of_one_le_left zero_le
        (ENNReal.one_le_ofReal.2 ((one_le_inv₀ hhk).2 (by linarith))))
      (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ((lintegral_mono_set (E.ball_mono x
        (by gcongr))).trans (lintegral_mono fun y ↦ by gcongr))) (by positivity)) hstep
    refine hle.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.ofReal_rpow_of_pos (by positivity),
      Real.inv_rpow hhk.le, ← Real.rpow_neg hhk.le, Real.rpow_neg_one, mul_assoc 2 C,
      ENNReal.ofReal_mul (p := 2 * (C * (s' - s)⁻¹)) (by positivity),
      ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]
    simp only [mul_assoc]
  · refine le_trans ?_ hδC
    rw [laverage, Measure.restrict_apply_univ] at hU
    rw [Measure.restrict_smul, one_mul]
    gcongr

/-- **Local boundedness for `DG⁺` with a source term** in an energy setting:
`u ≤ k + C ((⨍_{B(x, R)} (u − k)₊ᵖ)^{1/p} + K R^β)` in `B(x, R/2)`. -/
theorem ae_le_add_of_memDGPlusSource {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτν : τ < E.p / E.nu) :
    ∃ C : ℝ, 0 < C ∧ ∀ K β : ℝ, 0 ≤ K → 0 ≤ β → ∀ x R, 0 < R → ∀ u g, (u, g) ∈ E.adm x R →
      MemDGPlusSource E γ K β τ x R u g → ∀ k : ℝ, ∀ᵐ y ∂μ.restrict (E.ball x (R / 2)),
        u y ≤ k + C * (((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (u y' - k) 0 ^ E.p) ∂μ) ^
          (1 / E.p)).toReal + K * R ^ β) := by
  obtain ⟨δ, hδ, h⟩ := exists_ae_le_one_of_source E hγ hτ hτ1 hτν
  refine ⟨δ⁻¹ + 1, by positivity, fun K β hK hβ x R hR u g hadm hDG k ↦ ?_⟩
  set N := ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (u y' - k) 0 ^ E.p) ∂μ) ^
    (1 / E.p)).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hKR : 0 ≤ K * R ^ β := by positivity
  have hp : 0 < E.p := by linarith [E.one_lt_p]
  refine (ae_le_const_iff_forall_gt_measure_zero _ _).2 fun c hc ↦ ?_
  -- the normalized function `(u - k) / L` for a height `L` with `k + L < c`
  obtain ⟨L, hL, hLc⟩ := exists_between (lt_sub_iff_add_lt'.2 hc)
  have hL1 : K * R ^ β ≤ L ∧ N ≤ δ * L := by
    constructor
    · nlinarith [inv_pos.2 hδ]
    · rw [← inv_mul_le_iff₀ hδ]; nlinarith [inv_pos.2 hδ]
  have hL0 : 0 < L := lt_of_le_of_lt (by positivity) hL
  have h1 := h (1 / L * K) β (by positivity) hβ x R hR _ _
    (E.adm_affine x R _ hadm (1 / L) (-k / L) (by positivity))
    (hDG.affine hK (E.snd_nonneg x R _ hadm) (by positivity) _)
    (by rw [mul_assoc, one_div_mul_eq_div]; exact (div_le_one hL0).2 hL1.1) ?_
  · refine measure_mono_null (fun y (hy : c ≤ u y) ↦ ?_) (ae_iff.1 h1)
    rw [Set.mem_ofPred_eq, not_le, one_div_mul_eq_div, ← add_div, one_lt_div hL0]
    linarith
  · simp only [ofReal_max_affine_sub_rpow (one_div_pos.2 hL0),
      show (0 - -k / L) / (1 / L) = k by field_simp; ring]
    rw [laverage_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_div_assoc, ← laverage_eq,
      ofReal_rpow_mul_rpow_one_div (by positivity) hp, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), one_div_mul_eq_div, div_le_iff₀ hL0]
    exact hL1.2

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
  set A := ⨍⁻ y' in E.ball x R, ENNReal.ofReal (|u y'| ^ E.p) ∂μ
  have hA : A ≠ ⊤ := (setLAverage_lt_top (E.lintegral_lt_top x R (u, g) hadm).ne).ne
  -- the averages of `u₊ᵖ` and `u₋ᵖ` are at most `⨍ |u|ᵖ`
  have hmono : ∀ w : X → ℝ, (∀ y, max (w y - 0) 0 ≤ |u y|) →
      ((⨍⁻ y' in E.ball x R, ENNReal.ofReal (max (w y' - 0) 0 ^ E.p) ∂μ) ^ (1 / E.p)).toReal ≤
        (A ^ (1 / E.p)).toReal := fun w hw ↦ by
    refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA)
      (ENNReal.rpow_le_rpow (laverage_mono_ae (.of_forall fun y ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (le_max_right _ _) (hw y) hp0.le))) (by positivity))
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

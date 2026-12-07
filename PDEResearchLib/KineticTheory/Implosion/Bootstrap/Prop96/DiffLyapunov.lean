import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.Interface

/-!
# Scalar lemmas for the contraction estimate (BCGJVY §9.6, (9.82) to the end)

Part of `KineticTheory/Implosion/Bootstrap.lean`. BCGJVY close the estimate of the mixed
difference energy `E_{mix,Δ} = ε_s⁻¹E_{k+1,Δ} + ε_s^{−4/3}‖W₁_Δ‖²_{X^{2k}_{η_}}` by Grönwall with
the time-integrated coefficient `G(τ) = C∫₀^τ g/ε_s`, using the integrated dissipation (9.70d).
In Lean the integral of a non-integrable function is `0`, so we use instead a Lyapunov function:
if `E' ≤ KΨ'(E + M²)` then `(E + M²)e^{−KΨ}` is antitone (`add_le_mul_exp_of_hasDerivAt_le_df`),
with `Ψ` built from the `η̄`-energies of the two solutions and explicit exponential primitives
(`primExp_df`), so only pointwise differential inequalities are needed.

* `add_le_mul_exp_of_hasDerivAt_le_df`, `le_div_four_of_hasDerivAt_le_df`: the comparison lemma and
  its consequence
  `E ≤ M²/4` when `E(0) = 0` and `K(Ψ(s) − Ψ(0)) ≤ 1/5`;
* `primExp_df`, `hasDerivAt_primExp_df`, `primExp_sub_le_df`: `Φ = −(a/b)e^{−bs}`,
  `Φ' = ae^{−bs}`, `Φ(s) − Φ(0) ≤ a/b`;
* `eps_rpow_eq_df`, `Rs_rpow_eq_df`: `ε_s^p` and `R_s^q` as exponentials;
* `emix_deriv_df`: the pointwise inequality `E_mix' ≤ K G (E_mix + M²)` (BCGJVY (9.80)–(9.82)) from
  the differential inequalities of `E_{k+1,Δ}` and `‖W₁_Δ‖²_{X^{2k}_{η_}}`, with
  `G ≥ ε^{1/3−4ℓ}` (`G = g/ε`, (9.78)).
-/

open MeasureTheory Real Set Finset Filter

noncomputable section

namespace KineticTheory.Implosion

/-! ### The comparison lemma -/

/-- **The Lyapunov comparison**: if `E' ≤ KΨ'(E + M²)` on `(0, t)` (`K ≥ 0`), with `E`, `Ψ`
continuous on `[0, t]`, then `E(s) + M² ≤ (E(0) + M²)e^{K(Ψ(s) − Ψ(0))}` on `[0, t]`
(`(E + M²)e^{−KΨ}` is antitone). -/
theorem add_le_mul_exp_of_hasDerivAt_le_df {E E' Ψ Ψ' : ℝ → ℝ} {K M2 t : ℝ}
    (hcE : ContinuousOn E (Icc 0 t)) (hcΨ : ContinuousOn Ψ (Icc 0 t))
    (hdE : ∀ s ∈ Ioo 0 t, HasDerivAt E (E' s) s) (hdΨ : ∀ s ∈ Ioo 0 t, HasDerivAt Ψ (Ψ' s) s)
    (hineq : ∀ s ∈ Ioo 0 t, E' s ≤ K * Ψ' s * (E s + M2)) :
    ∀ s ∈ Icc 0 t, E s + M2 ≤ (E 0 + M2) * Real.exp (K * (Ψ s - Ψ 0)) := by
  set u : ℝ → ℝ := fun τ => (E τ + M2) * Real.exp (-(K * Ψ τ)) with hu
  have hud : ∀ τ ∈ Ioo 0 t, HasDerivAt u
      ((E' τ - K * Ψ' τ * (E τ + M2)) * Real.exp (-(K * Ψ τ))) τ := by
    intro τ hτ
    have h1 := ((hdΨ τ hτ).const_mul K).neg.exp
    refine ((hdE τ hτ).add_const M2).mul h1 |>.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hanti : AntitoneOn u (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (f' := fun τ => (E' τ - K * Ψ' τ * (E τ + M2)) * Real.exp (-(K * Ψ τ))) ?_ ?_ ?_
    · exact (hcE.add continuousOn_const).mul
        (continuous_exp.comp_continuousOn (hcΨ.const_smul K).neg)
    · intro τ hτ
      rw [interior_Icc] at hτ ⊢
      exact (hud τ hτ).hasDerivWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq τ hτ]) (Real.exp_pos _).le
  intro s hs
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, hs.1.trans hs.2⟩
  have h := hanti h0 hs hs.1
  simp only [hu] at h
  have he : Real.exp (K * (Ψ s - Ψ 0)) * Real.exp (-(K * Ψ s)) = Real.exp (-(K * Ψ 0)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos := Real.exp_pos (-(K * Ψ s))
  have h' : (E s + M2) * Real.exp (-(K * Ψ s)) ≤
      (E 0 + M2) * Real.exp (K * (Ψ s - Ψ 0)) * Real.exp (-(K * Ψ s)) := by
    rw [mul_assoc, he]; exact h
  exact le_of_mul_le_mul_right h' hpos

/-- `e^y − 1 ≤ 1/4` for `y ≤ 1/5`. -/
theorem exp_sub_one_le_quarter_df {y : ℝ} (hy : y ≤ 1 / 5) : Real.exp y - 1 ≤ 1 / 4 := by
  have h1 : Real.exp y ≤ Real.exp (1 / 5) := Real.exp_le_exp.2 hy
  have h2 : 4 / 5 ≤ Real.exp (-(1 / 5)) := by linarith [Real.add_one_le_exp (-(1 / 5))]
  have h3 : Real.exp (1 / 5) * Real.exp (-(1 / 5)) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : Real.exp (1 / 5) ≤ 5 / 4 := by nlinarith [Real.exp_pos (1 / 5)]
  linarith

/-- **The conclusion of the Lyapunov argument**: under the hypotheses of
`add_le_mul_exp_of_hasDerivAt_le_df` with
`E(0) = 0`, `M² ≥ 0`, `K ≥ 0` and `K(Ψ(s) − Ψ(0)) ≤ 1/5`, `E(s) ≤ M²/4`. -/
theorem le_div_four_of_hasDerivAt_le_df {E E' Ψ Ψ' : ℝ → ℝ} {K M2 t : ℝ} (hM2 : 0 ≤ M2)
    (hcE : ContinuousOn E (Icc 0 t)) (hcΨ : ContinuousOn Ψ (Icc 0 t))
    (hdE : ∀ s ∈ Ioo 0 t, HasDerivAt E (E' s) s) (hdΨ : ∀ s ∈ Ioo 0 t, HasDerivAt Ψ (Ψ' s) s)
    (hineq : ∀ s ∈ Ioo 0 t, E' s ≤ K * Ψ' s * (E s + M2)) (hE0 : E 0 = 0) {s : ℝ}
    (hs : s ∈ Icc 0 t) (hsmall : K * (Ψ s - Ψ 0) ≤ 1 / 5) : E s ≤ M2 / 4 := by
  have h := add_le_mul_exp_of_hasDerivAt_le_df hcE hcΨ hdE hdΨ hineq s hs
  rw [hE0, zero_add] at h
  have h2 := exp_sub_one_le_quarter_df hsmall
  have h3 : M2 * Real.exp (K * (Ψ s - Ψ 0)) ≤ M2 * (1 + 1 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hM2
  linarith

/-! ### Explicit primitives -/

/-- `Φ(s) = −(a/b)e^{−bs}`, a primitive of `ae^{−bs}`. -/
def primExp_df (a b s : ℝ) : ℝ := -(a / b) * Real.exp (-(b * s))

/-- If `b ≠ 0`, then the derivative of `primExp_df a b` at `s` is `a * Real.exp (-(b * s))`. -/
theorem hasDerivAt_primExp_df (a : ℝ) {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    HasDerivAt (primExp_df a b) (a * Real.exp (-(b * s))) s := by
  have h := (((hasDerivAt_id' s).const_mul b).neg.exp).const_mul (-(a / b))
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp

/-- `Φ(s) − Φ(0) ≤ a/b` for `a ≥ 0`, `b > 0`. -/
theorem primExp_sub_le_df {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (s : ℝ) :
    primExp_df a b s - primExp_df a b 0 ≤ a / b := by
  unfold primExp_df
  have : 0 ≤ a / b * Real.exp (-(b * s)) := by positivity
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  linarith

/-! ### `ε_s` and `R_s` as exponentials -/

/-- `ε_s^p = δ^p e^{−pωs}`. -/
theorem eps_rpow_eq_df (B' : Background) (Q : CollisionOperator) {δ : ℝ} (hδ : 0 < δ) (p s : ℝ) :
    (B'.eps Q δ s) ^ p = δ ^ p * Real.exp (-(p * omega Q.γ B'.r * s)) := by
  show (δ * Real.exp (-(omega Q.γ B'.r * s))) ^ p = _
  rw [Real.mul_rpow hδ.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; ring

/-- `R_s^q = R₀^q e^{(q/r)s}`. -/
theorem Rs_rpow_eq_df (B' : Background) (q s : ℝ) :
    B'.Rs s ^ q = B'.R0 ^ q * Real.exp (q / B'.r * s) := by
  have hR : 0 ≤ B'.R0 := by linarith [B'.one_le_R0]
  show (B'.R0 * Real.exp (s / B'.r)) ^ q = _
  rw [Real.mul_rpow hR (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; ring

/-- **The explicit part of the Lyapunov function**: `Φ`, a primitive of
`A₁ε_s^{1/2} + A₂R_s^{−r+1} + A₃ε_s^{1/3−4ℓ}` (the forcing of the `η̄`-energy inequality
(9.66)–(9.68), `boot_bar_deriv_bs`, and the term `ε_s^{1/3−4ℓ}` of `g/ε` (9.78)). -/
def phiPrim_df (B' : Background) (Q : CollisionOperator) (δ A1 A2 A3 s : ℝ) : ℝ :=
  primExp_df (A1 * δ ^ (1 / 2 : ℝ)) (1 / 2 * omega Q.γ B'.r) s +
    primExp_df (A2 * B'.R0 ^ (-B'.r + 1)) ((B'.r - 1) / B'.r) s +
    primExp_df (A3 * δ ^ (1 / 3 - 4 * ell)) ((1 / 3 - 4 * ell) * omega Q.γ B'.r) s

/-- If `0 < δ` and `0 < omega Q.γ B'.r`, then the derivative of `phiPrim_df B' Q δ A1 A2 A3` at
`s` is `A1 * (B'.eps Q δ s) ^ (1 / 2 : ℝ) + A2 * B'.Rs s ^ (-B'.r + 1) + A3 * (B'.eps Q δ s) ^ (1
/ 3 - 4 * ell)`. -/
theorem hasDerivAt_phiPrim_df (B' : Background) (Q : CollisionOperator) {δ : ℝ} (hδ : 0 < δ)
    (hω : 0 < omega Q.γ B'.r) (A1 A2 A3 s : ℝ) :
    HasDerivAt (phiPrim_df B' Q δ A1 A2 A3)
      (A1 * (B'.eps Q δ s) ^ (1 / 2 : ℝ) + A2 * B'.Rs s ^ (-B'.r + 1) +
        A3 * (B'.eps Q δ s) ^ (1 / 3 - 4 * ell)) s := by
  have hr : 1 < B'.r := B'.P.one_lt_r
  have hr0 : 0 < B'.r := by linarith
  have hb1 : 1 / 2 * omega Q.γ B'.r ≠ 0 := by positivity
  have hb2 : (B'.r - 1) / B'.r ≠ 0 := (div_pos (by linarith) hr0).ne'
  have hb3 : (1 / 3 - 4 * ell) * omega Q.γ B'.r ≠ 0 :=
    (mul_pos (by norm_num [ell]) hω).ne'
  have h := ((hasDerivAt_primExp_df (A1 * δ ^ (1 / 2 : ℝ)) hb1 s).add
    (hasDerivAt_primExp_df (A2 * B'.R0 ^ (-B'.r + 1)) hb2 s)).add
    (hasDerivAt_primExp_df (A3 * δ ^ (1 / 3 - 4 * ell)) hb3 s)
  refine h.congr_deriv ?_
  rw [eps_rpow_eq_df B' Q hδ, eps_rpow_eq_df B' Q hδ, Rs_rpow_eq_df]
  have e2 : -((B'.r - 1) / B'.r * s) = (-B'.r + 1) / B'.r * s := by ring
  have e1 : -(1 / 2 * omega Q.γ B'.r * s) = -(1 / 2 * omega Q.γ B'.r * s) := rfl
  rw [e2]
  ring

/-- `Φ(s) − Φ(0) ≤ 2A₁δ^{1/2}/ω + A₂R₀^{−r+1}r/(r − 1) + A₃δ^{1/3−4ℓ}/((1/3 − 4ℓ)ω)`
(`A_i ≥ 0`). -/
theorem phiPrim_sub_le_df (B' : Background) (Q : CollisionOperator) {δ A1 A2 A3 : ℝ}
    (hδ : 0 < δ) (hω : 0 < omega Q.γ B'.r) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (s : ℝ) :
    phiPrim_df B' Q δ A1 A2 A3 s - phiPrim_df B' Q δ A1 A2 A3 0 ≤
      A1 * δ ^ (1 / 2 : ℝ) / (1 / 2 * omega Q.γ B'.r) +
        A2 * B'.R0 ^ (-B'.r + 1) / ((B'.r - 1) / B'.r) +
        A3 * δ ^ (1 / 3 - 4 * ell) / ((1 / 3 - 4 * ell) * omega Q.γ B'.r) := by
  have hr : 1 < B'.r := B'.P.one_lt_r
  have hR : 0 ≤ B'.R0 := by linarith [B'.one_le_R0]
  have h1 := primExp_sub_le_df (a := A1 * δ ^ (1 / 2 : ℝ)) (by positivity)
    (show 0 < 1 / 2 * omega Q.γ B'.r by positivity) s
  have h2 := primExp_sub_le_df (a := A2 * B'.R0 ^ (-B'.r + 1))
    (mul_nonneg hA2 (Real.rpow_nonneg hR _))
    (div_pos (by linarith : (0 : ℝ) < B'.r - 1) (by linarith : (0 : ℝ) < B'.r)) s
  have h3 := primExp_sub_le_df (a := A3 * δ ^ (1 / 3 - 4 * ell)) (by positivity)
    (mul_pos (by norm_num [ell] : (0 : ℝ) < 1 / 3 - 4 * ell) hω) s
  unfold phiPrim_df
  linarith

/-! ### The mixed energy -/

/-- **The pointwise inequality for the mixed difference energy** (BCGJVY (9.80)–(9.82)), with
`ε = ε_s ∈ (0, δ]`, `δ ≤ 1`: if
`E' ≤ −2λE − (c/ε)L² + K₁G(E + m²) + K₁ε^{−2ℓ}(x² + m²)` (9.80),
`X' ≤ −2λx² + C₂ε²xm + C₂Lx` (9.81) (`X = x²`),
`m ≤ C_m M ε^{2/3−ℓ}`, `G ≥ ε^{1/3−4ℓ}`, `λ > ω`, and `δ` is small,
`(C₂²/(4c) + C₂ + K₁)δ^{1/3−2ℓ} ≤ 2λ − (4/3)ω`, then for
`E_mix' = ε⁻¹E' + ωε⁻¹E + ε^{−4/3}X' + (4/3)ωε^{−4/3}x²` (the derivative of
`ε⁻¹E + ε^{−4/3}x²` along `ε_s = δe^{−ωs}`),
`E_mix' ≤ (K₁ + (2K₁ + C₂)C_m²) G (ε⁻¹E + ε^{−4/3}x² + M²)`. -/
theorem emix_deriv_df {ε δ ω lam c K1 C2 Cm G E E' x X' L m M : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ)
    (hδ1 : δ ≤ 1) (hω : 0 < ω) (hlam : ω < lam) (hc : 0 < c) (hK1 : 0 ≤ K1) (hC2 : 0 ≤ C2)
    (hE : 0 ≤ E) (hm : 0 ≤ m)
    (hG : ε ^ (1 / 3 - 4 * ell) ≤ G) (hmb : m ≤ Cm * M * ε ^ (2 / 3 - ell))
    (hE' : E' ≤ -(2 * lam) * E - c / ε * L ^ 2 + K1 * G * (E + m ^ 2) +
      K1 * ε ^ (-(2 * ell)) * (x ^ 2 + m ^ 2))
    (hX' : X' ≤ -(2 * lam) * x ^ 2 + C2 * ε ^ 2 * x * m + C2 * L * x)
    (hsmall : (C2 ^ 2 / (4 * c) + C2 + K1) * δ ^ (1 / 3 - 2 * ell) ≤ 2 * lam - 4 / 3 * ω) :
    ε⁻¹ * E' + ω * (ε⁻¹ * E) + ε ^ (-(4 / 3 : ℝ)) * X' + 4 / 3 * ω * (ε ^ (-(4 / 3 : ℝ)) * x ^ 2) ≤
      (K1 + (2 * K1 + C2) * Cm ^ 2) * G * (ε⁻¹ * E + ε ^ (-(4 / 3 : ℝ)) * x ^ 2 + M ^ 2) := by
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have hε1 : ε ≤ 1 := hεδ.trans hδ1
  have hpow : ∀ {p q : ℝ}, p ≤ q → ε ^ q ≤ ε ^ p := fun h =>
    Real.rpow_le_rpow_of_exponent_ge hε hε1 h
  have rp : ∀ p : ℝ, 0 ≤ ε ^ p := fun p => Real.rpow_nonneg hε.le p
  have radd : ∀ p q : ℝ, ε ^ p * ε ^ q = ε ^ (p + q) := fun p q => (Real.rpow_add hε p q).symm
  have hinv : ε⁻¹ = ε ^ (-1 : ℝ) := (Real.rpow_neg_one ε).symm
  have hsq : ε ^ 2 = ε ^ (2 : ℝ) := by norm_cast
  -- notation: `Y = ε^{−4/3}x²`, `Z = ε⁻¹E`
  obtain ⟨q, hq⟩ : ∃ q, q = ε ^ (-(4 / 3 : ℝ)) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.rpow_pos_of_pos hε _
  rw [← hq]
  have hG0 : 0 ≤ G := (rp _).trans hG
  -- `m² ≤ C_m² M² ε^{4/3−2ℓ}`
  have hm2 : m ^ 2 ≤ Cm ^ 2 * M ^ 2 * ε ^ (4 / 3 - 2 * ell) := by
    have h := pow_le_pow_left₀ hm hmb 2
    have e0 : (ε ^ (2 / 3 - ell)) ^ 2 = ε ^ (4 / 3 - 2 * ell) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
    have e : (Cm * M * ε ^ (2 / 3 - ell)) ^ 2 = Cm ^ 2 * M ^ 2 * ε ^ (4 / 3 - 2 * ell) := by
      rw [mul_pow, mul_pow, e0]
    linarith
  have hCM : 0 ≤ Cm ^ 2 * M ^ 2 := by positivity
  -- the `m²` terms are `≤ G M²`
  have tm1 : ε⁻¹ * m ^ 2 ≤ Cm ^ 2 * M ^ 2 := by
    have h1 : ε⁻¹ * m ^ 2 ≤ Cm ^ 2 * M ^ 2 * (ε⁻¹ * ε ^ (4 / 3 - 2 * ell)) := by
      have := mul_le_mul_of_nonneg_left hm2 hεi.le; linarith
    have h2 : ε⁻¹ * ε ^ (4 / 3 - 2 * ell) ≤ 1 := by
      rw [hinv, radd]; exact Real.rpow_le_one hε.le hε1 (by norm_num [ell])
    linarith [mul_le_mul_of_nonneg_left h2 hCM]
  have tm2 : ε⁻¹ * ε ^ (-(2 * ell)) * m ^ 2 ≤ Cm ^ 2 * M ^ 2 * G := by
    have h1 : ε⁻¹ * ε ^ (-(2 * ell)) * m ^ 2 ≤
        Cm ^ 2 * M ^ 2 * (ε⁻¹ * ε ^ (-(2 * ell)) * ε ^ (4 / 3 - 2 * ell)) := by
      have := mul_le_mul_of_nonneg_left hm2 (mul_nonneg hεi.le (rp (-(2 * ell)))); linarith
    have h2 : ε⁻¹ * ε ^ (-(2 * ell)) * ε ^ (4 / 3 - 2 * ell) ≤ G := by
      rw [hinv, radd, radd]; exact (hpow (by norm_num [ell])).trans hG
    linarith [mul_le_mul_of_nonneg_left h2 hCM]
  -- Young for `C₂ q L x` and `C₂ q ε² x m`
  have hqx : q * ε ^ (4 / 3 : ℝ) = 1 := by
    rw [hq, radd]; norm_num
  have y1 : q * (C2 * L * x) ≤ c * (ε⁻¹ * ε⁻¹) * L ^ 2 +
      C2 ^ 2 / (4 * c) * ε ^ (2 / 3 : ℝ) * (q * x ^ 2) := by
    -- `C₂ q L x = (ε⁻¹L)(C₂ ε q x ...)`
    have e : q * (C2 * L * x) = C2 * (q * ε * x) * (ε⁻¹ * L) := by
      field_simp
    have hy := young_eps_half (C := C2) (N := q * ε * x) (L := ε⁻¹ * L) hc
      (show (0 : ℝ) < 1 by norm_num)
    have e2 : (q * ε * x) ^ 2 = ε ^ (2 / 3 : ℝ) * (q * x ^ 2) := by
      have : q * ε ^ 2 = ε ^ (2 / 3 : ℝ) := by
        rw [hq, hsq, radd]; norm_num
      calc (q * ε * x) ^ 2 = (q * ε ^ 2) * (q * x ^ 2) := by ring
        _ = _ := by rw [this]
    rw [e]
    calc C2 * (q * ε * x) * (ε⁻¹ * L) ≤ c / 1 * (ε⁻¹ * L) ^ 2 +
          C2 ^ 2 / (4 * c) * 1 * (q * ε * x) ^ 2 := hy
      _ = _ := by rw [e2]; ring
  have y2 : q * (C2 * ε ^ 2 * x * m) ≤ C2 / 2 * ε ^ (4 / 3 : ℝ) * (q * x ^ 2) +
      C2 / 2 * ε ^ (4 / 3 : ℝ) * m ^ 2 := by
    -- `q ε² x m = ε^{4/3}(q^{1/2}x)(q^{1/2}... )`: use `2ab ≤ a² + b²` with `a = qε^{4/3}x`
    have e : q * (C2 * ε ^ 2 * x * m) = C2 * ε ^ (4 / 3 : ℝ) * ((q * ε ^ (2 / 3 : ℝ) * x) * m) := by
      have : q * ε ^ 2 = ε ^ (4 / 3 : ℝ) * (q * ε ^ (2 / 3 : ℝ)) := by
        rw [hq, hsq, radd, radd, radd]; norm_num
      calc q * (C2 * ε ^ 2 * x * m) = C2 * (q * ε ^ 2) * x * m := by ring
        _ = _ := by rw [this]; ring
    have hq2 : (q * ε ^ (2 / 3 : ℝ) * x) ^ 2 = q * x ^ 2 := by
      have : q * (ε ^ (2 / 3 : ℝ)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, hq, radd]; norm_num
      calc (q * ε ^ (2 / 3 : ℝ) * x) ^ 2 = (q * (ε ^ (2 / 3 : ℝ)) ^ 2) * (q * x ^ 2) := by ring
        _ = _ := by rw [this, one_mul]
    rw [e]
    have hab := two_mul_le_add_sq (q * ε ^ (2 / 3 : ℝ) * x) m
    rw [hq2] at hab
    have h43 : 0 ≤ C2 * ε ^ (4 / 3 : ℝ) := mul_nonneg hC2 (rp _)
    have := mul_le_mul_of_nonneg_left hab h43
    linarith
  -- `ε^{2/3}, ε^{4/3}, ε^{1/3−2ℓ} ≤ δ^{1/3−2ℓ}`
  have hd : ε ^ (1 / 3 - 2 * ell) ≤ δ ^ (1 / 3 - 2 * ell) :=
    Real.rpow_le_rpow hε.le hεδ (by norm_num [ell])
  have p1 : ε ^ (2 / 3 : ℝ) ≤ δ ^ (1 / 3 - 2 * ell) := (hpow (by norm_num [ell])).trans hd
  have p2 : ε ^ (4 / 3 : ℝ) ≤ δ ^ (1 / 3 - 2 * ell) := (hpow (by norm_num [ell])).trans hd
  have p3 : ε⁻¹ * ε ^ (-(2 * ell)) * ε ^ (4 / 3 : ℝ) ≤ δ ^ (1 / 3 - 2 * ell) := by
    rw [hinv, radd, radd]; exact (hpow (by norm_num [ell])).trans hd
  have p4 : ε ^ (4 / 3 : ℝ) * m ^ 2 ≤ Cm ^ 2 * M ^ 2 * G := by
    have h1 := mul_le_mul_of_nonneg_left hm2 (rp (4 / 3 : ℝ))
    have h2 : ε ^ (4 / 3 : ℝ) * ε ^ (4 / 3 - 2 * ell) ≤ G := by
      rw [radd]; exact (hpow (by norm_num [ell])).trans hG
    linarith [mul_le_mul_of_nonneg_left h2 hCM]
  -- combine
  have hY : 0 ≤ q * x ^ 2 := by positivity
  have hZ : 0 ≤ ε⁻¹ * E := by positivity
  have hx2 : ε⁻¹ * ε ^ (-(2 * ell)) * x ^ 2 = (ε⁻¹ * ε ^ (-(2 * ell)) * ε ^ (4 / 3 : ℝ)) *
      (q * x ^ 2) := by
    calc ε⁻¹ * ε ^ (-(2 * ell)) * x ^ 2 = ε⁻¹ * ε ^ (-(2 * ell)) * (q * ε ^ (4 / 3 : ℝ)) * x ^ 2 :=
          by rw [hqx, mul_one]
      _ = _ := by ring
  have hsY : (C2 ^ 2 / (4 * c) * ε ^ (2 / 3 : ℝ) + C2 / 2 * ε ^ (4 / 3 : ℝ) +
      K1 * (ε⁻¹ * ε ^ (-(2 * ell)) * ε ^ (4 / 3 : ℝ))) * (q * x ^ 2) ≤
      (2 * lam - 4 / 3 * ω) * (q * x ^ 2) := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hsmall) hY
    have := mul_le_mul_of_nonneg_left p1 (by positivity : (0 : ℝ) ≤ C2 ^ 2 / (4 * c))
    have := mul_le_mul_of_nonneg_left p2 (by positivity : (0 : ℝ) ≤ C2 / 2)
    have := mul_le_mul_of_nonneg_left p3 hK1
    have : 0 ≤ C2 / 2 * δ ^ (1 / 3 - 2 * ell) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hε.le.trans hεδ) _)
    linarith
  rw [div_eq_mul_inv] at hE'
  have hE1 := mul_le_mul_of_nonneg_left hE' hεi.le
  have hX1 := mul_le_mul_of_nonneg_left hX' hq0.le
  have hlamω' : -(2 * lam) * (ε⁻¹ * E) + ω * (ε⁻¹ * E) ≤ 0 := by
    have := mul_le_mul_of_nonneg_right (show ω - 2 * lam ≤ 0 by linarith) hZ
    linarith
  have hm1 := mul_le_mul_of_nonneg_left tm1 (mul_nonneg hK1 hG0)
  have hm2' := mul_le_mul_of_nonneg_left tm2 hK1
  have hm3 := mul_le_mul_of_nonneg_left p4 (by positivity : (0 : ℝ) ≤ C2 / 2)
  have hx2' : K1 * (ε⁻¹ * ε ^ (-(2 * ell)) * x ^ 2) =
      K1 * ((ε⁻¹ * ε ^ (-(2 * ell)) * ε ^ (4 / 3 : ℝ)) * (q * x ^ 2)) := by rw [hx2]
  have n1 : 0 ≤ K1 * G * (q * x ^ 2) := by positivity
  have n2 : 0 ≤ (2 * K1 + C2) * Cm ^ 2 * G * (ε⁻¹ * E) := by positivity
  have n3 : 0 ≤ (2 * K1 + C2) * Cm ^ 2 * G * (q * x ^ 2) := by positivity
  have n4 : 0 ≤ K1 * G * M ^ 2 := by positivity
  have n5 : 0 ≤ C2 / 2 * Cm ^ 2 * M ^ 2 * G := by positivity
  linarith

end KineticTheory.Implosion

end

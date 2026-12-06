import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop96.DiffCore

/-!
# The nonlinear term of the difference system (BCGJVY §9.6, (9.76)–(9.77))

Part of `KineticTheory/Implosion/Bootstrap.lean`. The bound of
`ε_s⁻¹⟨N_Δ, F̃_{Δ,m}⟩_{Y^{2k+2}_{η_}}` for the difference system (9.73):

* `MacroStability.nonlinDiff_pairing_le_df`: the eight pieces of `N_Δ` (`nonlinDiff_df`) by
  Theorem 8.1 — (8.2) with `(η₁, η₂) = (η_, η̄)` for `N(d, a)`, `N(D, a)` and `(η̄, η_)` for
  `N(b, d)`, `N(B_M, d)`; (8.4a) with `(η_, η̄)` for `N(d, A)` and `(η̄, η_)` for `N(b, D)`;
  (8.4b) (`nonlinear_macro'`) for `N(D, A)`, `N(B_M, D)` — and `‖F_M(w)‖_{Y^n_η} ≲ ‖w‖_{X^n_η}`;
* `inv_mul_le_two_mul_inv_mul_sq_add_df`: the scalar Young step giving the form (9.77)–(9.78),
  `ε⁻¹|⟨N_Δ, F̃_{Δ,m}⟩| ≤ 2u ε⁻¹L² + K((ε⁻¹(L_a² + L_b²) + ε^{1/3−4ℓ})(E + m²) +
  ε^{−2ℓ}(x² + m²))`, with `g/ε = ε⁻¹(L_a² + L_b²) + ε^{1/3−4ℓ}` (9.78).
-/

open MeasureTheory Real Set Finset Filter
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion


variable {B : Background} {Q : CollisionOperator} {Wt : SpatialWeight} {P : Parameters B Q}

/-- The bookkeeping of `nonlinDiff_pairing_le_df` (scalar form): the eight bounds of Theorem 8.1,
with the `Y`-norms of the macroscopic parts bounded by `K_f` times `X`-norms, sum to the
stated bound. -/
theorem nonlin_combine_df {C1 C2 C3 C4 C5 Kf t1 t2 t3 t4 t5 t6 t7 t8 L La Lb Nd Yb XA XB XAl XBl
    XDl XA4 XB4 XD4 YA YB YAl YBl YDl YA4 YB4 YD4 : ℝ}
    (h1 : |t1| ≤ C1 * Nd * La * L) (h2 : |t2| ≤ C3 * L * YA * L)
    (h3 : |t3| ≤ C1 * YDl * La * L) (h4 : |t4| ≤ C4 * (YD4 * YAl + YDl * YA4) * L)
    (h5 : |t5| ≤ C2 * Yb * L * L) (h6 : |t6| ≤ C5 * Lb * YDl * L)
    (h7 : |t7| ≤ C2 * YB * L * L) (h8 : |t8| ≤ C4 * (YB4 * YDl + YBl * YD4) * L)
    (cA : YA ≤ Kf * XA) (cB : YB ≤ Kf * XB) (cAl : YAl ≤ Kf * XAl) (cBl : YBl ≤ Kf * XBl)
    (cDl : YDl ≤ Kf * XDl) (cA4 : YA4 ≤ Kf * XA4) (cB4 : YB4 ≤ Kf * XB4) (cD4 : YD4 ≤ Kf * XD4)
    (hKf : 1 ≤ Kf) (hL : 0 ≤ L) (hLa : 0 ≤ La) (hLb : 0 ≤ Lb) (hNd : 0 ≤ Nd) (hYb : 0 ≤ Yb)
    (pA : 0 ≤ XA) (pB : 0 ≤ XB) (pAl : 0 ≤ XAl) (pBl : 0 ≤ XBl) (pDl : 0 ≤ XDl)
    (pA4 : 0 ≤ XA4) (pB4 : 0 ≤ XB4) (pD4 : 0 ≤ XD4)
    (qA : 0 ≤ YA) (qB : 0 ≤ YB) (qAl : 0 ≤ YAl) (qBl : 0 ≤ YBl) (qDl : 0 ≤ YDl)
    (qA4 : 0 ≤ YA4) (qB4 : 0 ≤ YB4) (qD4 : 0 ≤ YD4) :
    |t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8| ≤
      (|C1| + |C2| + |C3| + |C4| + |C5|) * Kf ^ 2 * ((Yb + XA + XB) * L ^ 2 +
        (Nd + XDl) * (La + Lb) * L + (XD4 * (XAl + XBl) + XDl * (XA4 + XB4)) * L) := by
  set K := |C1| + |C2| + |C3| + |C4| + |C5| with hK
  have a1 := abs_nonneg C1; have a2 := abs_nonneg C2; have a3 := abs_nonneg C3
  have a4 := abs_nonneg C4; have a5 := abs_nonneg C5
  have hK0 : 0 ≤ K := by positivity
  have hKf0 : 0 ≤ Kf := by linarith
  have k1 : ∀ c : ℝ, |c| ≤ K → |c| ≤ K * Kf ^ 2 := fun c hc =>
    hc.trans (le_mul_of_one_le_right hK0 (by nlinarith))
  have k2 : ∀ c : ℝ, |c| ≤ K → |c| * Kf ≤ K * Kf ^ 2 := fun c hc => by
    rw [sq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc hKf0).trans (le_mul_of_one_le_right (by positivity) hKf)
  have k3 : ∀ c : ℝ, |c| ≤ K → |c| * Kf ^ 2 ≤ K * Kf ^ 2 := fun c hc =>
    mul_le_mul_of_nonneg_right hc (by positivity)
  have b1 : |C1| ≤ K := by rw [hK]; linarith
  have b2 : |C2| ≤ K := by rw [hK]; linarith
  have b3 : |C3| ≤ K := by rw [hK]; linarith
  have b4 : |C4| ≤ K := by rw [hK]; linarith
  have b5 : |C5| ≤ K := by rw [hK]; linarith
  have u : ∀ {c y : ℝ}, 0 ≤ y → c * y ≤ |c| * y := fun hy =>
    mul_le_mul_of_nonneg_right (le_abs_self _) hy
  have s1 : |t1| ≤ K * Kf ^ 2 * (Nd * La * L) := by
    calc |t1| ≤ |C1| * (Nd * La * L) := by
          have := u (c := C1) (mul_nonneg (mul_nonneg hNd hLa) hL); rw [← mul_assoc,
            ← mul_assoc] at this; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (k1 _ b1) (by positivity)
  have s2 : |t2| ≤ K * Kf ^ 2 * (XA * L ^ 2) := by
    calc |t2| ≤ |C3| * (L * YA * L) := by
          have := u (c := C3) (mul_nonneg (mul_nonneg hL qA) hL); rw [← mul_assoc,
            ← mul_assoc] at this; linarith
      _ ≤ |C3| * (L * (Kf * XA) * L) := by gcongr
      _ = |C3| * Kf * (XA * L ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (k2 _ b3) (by positivity)
  have s3 : |t3| ≤ K * Kf ^ 2 * (XDl * La * L) := by
    calc |t3| ≤ |C1| * (YDl * La * L) := by
          have := u (c := C1) (mul_nonneg (mul_nonneg qDl hLa) hL); rw [← mul_assoc,
            ← mul_assoc] at this; linarith
      _ ≤ |C1| * ((Kf * XDl) * La * L) := by gcongr
      _ = |C1| * Kf * (XDl * La * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (k2 _ b1) (by positivity)
  have s4 : |t4| ≤ K * Kf ^ 2 * (XD4 * XAl * L + XDl * XA4 * L) := by
    calc |t4| ≤ |C4| * ((YD4 * YAl + YDl * YA4) * L) := by
          have := u (c := C4) (mul_nonneg (by positivity : 0 ≤ YD4 * YAl + YDl * YA4) hL)
          rw [← mul_assoc] at this; linarith
      _ ≤ |C4| * (((Kf * XD4) * (Kf * XAl) + (Kf * XDl) * (Kf * XA4)) * L) := by gcongr
      _ = |C4| * Kf ^ 2 * (XD4 * XAl * L + XDl * XA4 * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (k3 _ b4) (by positivity)
  have s5 : |t5| ≤ K * Kf ^ 2 * (Yb * L ^ 2) := by
    calc |t5| ≤ |C2| * (Yb * L * L) := by
          have := u (c := C2) (mul_nonneg (mul_nonneg hYb hL) hL); rw [← mul_assoc,
            ← mul_assoc] at this; linarith
      _ = |C2| * (Yb * L ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (k1 _ b2) (by positivity)
  have s6 : |t6| ≤ K * Kf ^ 2 * (XDl * Lb * L) := by
    calc |t6| ≤ |C5| * (Lb * YDl * L) := by
          have := u (c := C5) (mul_nonneg (mul_nonneg hLb qDl) hL); rw [← mul_assoc,
            ← mul_assoc] at this; linarith
      _ ≤ |C5| * (Lb * (Kf * XDl) * L) := by gcongr
      _ = |C5| * Kf * (XDl * Lb * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (k2 _ b5) (by positivity)
  have s7 : |t7| ≤ K * Kf ^ 2 * (XB * L ^ 2) := by
    calc |t7| ≤ |C2| * (YB * L * L) := by
          have := u (c := C2) (mul_nonneg (mul_nonneg qB hL) hL); rw [← mul_assoc,
            ← mul_assoc] at this; linarith
      _ ≤ |C2| * ((Kf * XB) * L * L) := by gcongr
      _ = |C2| * Kf * (XB * L ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (k2 _ b2) (by positivity)
  have s8 : |t8| ≤ K * Kf ^ 2 * (XD4 * XBl * L + XDl * XB4 * L) := by
    calc |t8| ≤ |C4| * ((YB4 * YDl + YBl * YD4) * L) := by
          have := u (c := C4) (mul_nonneg (by positivity : 0 ≤ YB4 * YDl + YBl * YD4) hL)
          rw [← mul_assoc] at this; linarith
      _ ≤ |C4| * (((Kf * XB4) * (Kf * XDl) + (Kf * XBl) * (Kf * XD4)) * L) := by gcongr
      _ = |C4| * Kf ^ 2 * (XD4 * XBl * L + XDl * XB4 * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (k3 _ b4) (by positivity)
  have hNdL : 0 ≤ K * Kf ^ 2 * (Nd * Lb * L) := by positivity
  have e : K * Kf ^ 2 * ((Yb + XA + XB) * L ^ 2 + (Nd + XDl) * (La + Lb) * L +
      (XD4 * (XAl + XBl) + XDl * (XA4 + XB4)) * L) =
      K * Kf ^ 2 * (Nd * La * L) + K * Kf ^ 2 * (XA * L ^ 2) +
        K * Kf ^ 2 * (XDl * La * L) + K * Kf ^ 2 * (XD4 * XAl * L + XDl * XA4 * L) +
        K * Kf ^ 2 * (Yb * L ^ 2) + K * Kf ^ 2 * (XDl * Lb * L) +
        K * Kf ^ 2 * (XB * L ^ 2) + K * Kf ^ 2 * (XD4 * XBl * L + XDl * XB4 * L) +
        K * Kf ^ 2 * (Nd * Lb * L) := by ring
  rw [e]
  have hs := abs_add_le (t1 + t2 + t3 + t4 + t5 + t6 + t7) t8
  have hs7 := abs_add_le (t1 + t2 + t3 + t4 + t5 + t6) t7
  have hs6 := abs_add_le (t1 + t2 + t3 + t4 + t5) t6
  have hs5 := abs_add_le (t1 + t2 + t3 + t4) t5
  have hs4 := abs_add_le (t1 + t2 + t3) t4
  have hs3 := abs_add_le (t1 + t2) t3
  have hs2 := abs_add_le t1 t2
  linarith

namespace MacroStability

/-- **The eight pieces of `⟨N_Δ, F̃_{Δ,m}⟩_{Y^{2k+2}_{η_}}`** (BCGJVY (9.76a)–(9.76c), by
Theorem 8.1): for `a = F̃ᵃ_m`, `b = F̃ᵇ_m`, `d = F̃_{Δ,m}` phase-regular at `η̄` and
`A = F_M(w_A)`, `B_M = F_M(w_B)`, `D = F_M(w_D)` with `w_A`, `w_B`, `w_D` macro-regular at `η̄`,
`|⟨N_Δ, d⟩| ≤ C((‖b‖_{Y_{η̄}} + ‖w_A‖_{X_{η̄}} + ‖w_B‖_{X_{η̄}})L² +
(‖d‖_{Y_{η_}} + ‖w_D‖_{X_{η_}})(L_a + L_b)L +
(‖w_D‖_{X^{2k}_{η_}}(‖w_A‖_{X_{η_}} + ‖w_B‖_{X_{η_}}) +
‖w_D‖_{X_{η_}}(‖w_A‖_{X^{2k}_{η_}} + ‖w_B‖_{X^{2k}_{η_}}))L)`, where unlabeled orders are
`2k + 2`, `L = ‖d‖_{Y^{2k+2}_{Λ,η_}}`, `L_a = ‖a‖_{Y^{2k+2}_{Λ,η̄}}`,
`L_b = ‖b‖_{Y^{2k+2}_{Λ,η̄}}`. -/
theorem nonlinDiff_pairing_le_df (E : B.CollisionYEstimates Q Wt) (H : MacroStability B Q Wt P)
    (hEta : E.etaLow = P.etaLow) (hk22 : 22 ≤ 2 * P.k + 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (a b d : PhaseFn)
      (wA wB wD : MacroField), IsPhaseRegular (etaBar B.r) a → IsPhaseRegular (etaBar B.r) b →
      IsPhaseRegular (etaBar B.r) d → IsMacroRegular (etaBar B.r) wA →
      IsMacroRegular (etaBar B.r) wB → IsMacroRegular (etaBar B.r) wD →
      |B'.YkInner Wt s P.ν (2 * P.k + 2) P.etaLow
          (B'.nonlinDiff_df Q s a (B'.FM s wA) b (B'.FM s wB) d (B'.FM s wD)) d| ≤
        C * ((B'.YkNorm Wt s P.ν (2 * P.k + 2) (etaBar B.r) b +
              H.X (2 * P.k + 2) (etaBar B.r) wA + H.X (2 * P.k + 2) (etaBar B.r) wB) *
            B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow d ^ 2 +
          (B'.YkNorm Wt s P.ν (2 * P.k + 2) P.etaLow d + H.X (2 * P.k + 2) P.etaLow wD) *
            (B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) a +
              B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) (etaBar B.r) b) *
            B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow d +
          (H.X (2 * P.k) P.etaLow wD * (H.X (2 * P.k + 2) P.etaLow wA +
              H.X (2 * P.k + 2) P.etaLow wB) +
            H.X (2 * P.k + 2) P.etaLow wD * (H.X (2 * P.k) P.etaLow wA +
              H.X (2 * P.k) P.etaLow wB)) *
            B'.YkLamNorm Q Wt s P.ν (2 * P.k + 2) P.etaLow d) := by
  set ηb := etaBar B.r with hηb
  set ηl := P.etaLow with hηl
  set k' := 2 * P.k + 2 with hk'
  set ν := P.ν with hνdef
  have hν0 := P.ν_pos
  have hν1 := P.ν_le_one
  have hηle : ηl ≤ ηb := etaLow_le_etaBar_bs P
  have hk10 : 10 ≤ P.k := by omega
  have hk'e : Even k' := ⟨P.k + 1, by rw [hk']; ring⟩
  have hk4e : Even (k' - 4) := ⟨P.k - 1, by rw [hk']; omega⟩
  have e4 : 2 * (P.k - 1) = k' - 4 := by rw [hk']; omega
  have e4' : 2 * (P.k - 1 + 1) = 2 * P.k := by omega
  have memb : ηb ∈ Icc E.etaLow ηb := ⟨E.etaLow_lt.le, le_rfl⟩
  have meml : ηl ∈ Icc E.etaLow ηb := ⟨hEta.le, hηle⟩
  -- Theorem 8.1
  obtain ⟨C1, hC1⟩ := E.nonlinear ν hν0 hν1 k' ηl ηl ηb meml meml memb le_rfl
  obtain ⟨C2, hC2⟩ := E.nonlinear ν hν0 hν1 k' ηl ηb ηl meml memb meml (by rw [add_comm])
  obtain ⟨C3, hC3⟩ := E.nonlinear_macro ν hν0 hν1 k' ηl ηl ηb hk22 meml meml memb le_rfl
  obtain ⟨C5, hC5⟩ := E.nonlinear_macro ν hν0 hν1 k' ηl ηb ηl hk22 meml memb meml
    (by rw [add_comm])
  obtain ⟨C4, hC4⟩ := E.nonlinear_macro' ν hν0 hν1 k' ηl hk22 meml
  -- `‖F_M(w)‖_Y ≲ ‖w‖_X`
  obtain ⟨CFb, hCFb0, hCFb⟩ := Background.CrossAux.YkNorm_FM_le_even B Wt hν0 hk'e ηb
    (H.ϖ k' ηb) (H.ϖ_pos _ _)
  obtain ⟨CFl, hCFl0, hCFl⟩ := Background.CrossAux.YkNorm_FM_le_even B Wt hν0 hk'e ηl
    (H.ϖ k' ηl) (H.ϖ_pos _ _)
  obtain ⟨CF4, hCF40, hCF4⟩ := Background.CrossAux.YkNorm_FM_le_even B Wt hν0 hk4e ηl
    (H.ϖ (k' - 4) ηl) (H.ϖ_pos _ _)
  obtain ⟨Cn4, hCn40, hCn4⟩ := XnNorm_even_le_bs Wt (P.k - 1) 1 ηl
    (H.ϖ_pos (2 * (P.k - 1)) ηl).le (H.ϖ_pos (2 * P.k) ηl)
  set K0 := |C1| + |C2| + |C3| + |C4| + |C5| with hK0
  set Kf := 1 + CFb + CFl + CF4 * Cn4 with hKf
  have hKf1 : 1 ≤ Kf := by rw [hKf]; nlinarith [mul_nonneg hCF40 hCn40]
  refine ⟨K0 * Kf ^ 2, by positivity, ?_⟩
  intro B' hB s hs a b d wA wB wD ha hb hd hwA hwB hwD
  have hmax : max k' 22 = k' := max_eq_left hk22
  have hFMb : ∀ {w : MacroField}, IsMacroRegular ηb w → IsPhaseRegular ηb (B'.FM s w) :=
    fun hw => (B'.isRegularFamily_FM_rf hw).isPhaseRegular s
  have hFMl : ∀ {w : MacroField}, IsMacroRegular ηb w → IsPhaseRegular ηl (B'.FM s w) :=
    fun hw => isPhaseRegular_mono_bs hηle (hFMb hw)
  have hFMe : ∀ {w : MacroField}, IsMacroRegular ηb w → IsPhaseRegular E.etaLow (B'.FM s w) :=
    fun hw => by rw [hEta]; exact hFMl hw
  have hmac : ∀ w, B'.projMacro s (B'.FM s w) = B'.FM s w := fun w => B'.projMacro_FM_bs s w
  have hdl : IsPhaseRegular ηl d := isPhaseRegular_mono_bs hηle hd
  -- the Y-norms of the macroscopic parts
  have hF4 := mul_nonneg hCF40 hCn40
  have hCFbK : CFb ≤ Kf := by rw [hKf]; linarith
  have hCFlK : CFl ≤ Kf := by rw [hKf]; linarith
  have hF4K : CF4 * Cn4 ≤ Kf := by rw [hKf]; linarith
  have yb : ∀ {w : MacroField}, IsMacroRegular ηb w →
      B'.YkNorm Wt s ν k' ηb (B'.FM s w) ≤ Kf * H.X k' ηb w := fun hw =>
    (hCFb B' hB s hs _ hw).trans (mul_le_mul_of_nonneg_right hCFbK (Real.sqrt_nonneg _))
  have yl : ∀ {w : MacroField}, IsMacroRegular ηb w →
      B'.YkNorm Wt s ν k' ηl (B'.FM s w) ≤ Kf * H.X k' ηl w := fun hw =>
    (hCFl B' hB s hs _ (isMacroRegular_mono_bs hηle hw)).trans (mul_le_mul_of_nonneg_right
      hCFlK (Real.sqrt_nonneg _))
  have y4 : ∀ {w : MacroField}, IsMacroRegular ηb w →
      B'.YkNorm Wt s ν (k' - 4) ηl (B'.FM s w) ≤ Kf * H.X (2 * P.k) ηl w := by
    intro w hw
    have hwl := isMacroRegular_mono_bs hηle hw
    have h1 := hCF4 B' hB s hs w hwl
    have h2 := hCn4 w hwl
    rw [e4, e4'] at h2
    calc B'.YkNorm Wt s ν (k' - 4) ηl (B'.FM s w)
        ≤ CF4 * XnNorm Wt (k' - 4) ηl (H.ϖ (k' - 4) ηl) w := h1
      _ ≤ CF4 * (Cn4 * H.X (2 * P.k) ηl w) := mul_le_mul_of_nonneg_left h2 hCF40
      _ = (CF4 * Cn4) * H.X (2 * P.k) ηl w := by ring
      _ ≤ Kf * H.X (2 * P.k) ηl w := mul_le_mul_of_nonneg_right hF4K (Real.sqrt_nonneg _)
  have h1 := hC1 B' hB s hs d a d hdl ha hdl
  have h2 := hC3 B' hB s hs d _ d hdl (hFMb hwA) hdl (hmac wA)
  have h3 := hC1 B' hB s hs _ a d (hFMl hwD) ha hdl
  have h4 := hC4 B' hB s hs _ _ d (hFMe hwD) (hFMe hwA) hdl (hmac wA)
  have h5 := hC2 B' hB s hs b d d hb hdl hdl
  have h6 := hC5 B' hB s hs b _ d hb (hFMl hwD) hdl (hmac wD)
  have h7 := hC2 B' hB s hs _ d d (hFMb hwB) hdl hdl
  have h8 := hC4 B' hB s hs _ _ d (hFMe hwB) (hFMe hwD) hdl (hmac wD)
  rw [hmax] at h1 h3 h5 h7
  rw [hEta] at h4 h8
  obtain ⟨-, hsplit⟩ := Background.YkInner_nonlinDiff_df Q Wt (ν := ν) (k := k') hB hs hηle ha
    (hFMb hwA) hb (hFMb hwB) hd (hFMb hwD) hdl
  rw [hsplit]
  have hYF : ∀ (n : ℕ) (η : ℝ) (w : MacroField), 0 ≤ B'.YkNorm Wt s ν n η (B'.FM s w) :=
    fun _ _ _ => B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hX : ∀ (n : ℕ) (η : ℝ) (w : MacroField), 0 ≤ H.X n η w := fun _ _ _ => Real.sqrt_nonneg _
  exact nonlin_combine_df h1 h2 h3 h4 h5 h6 h7 h8 (yb hwA) (yb hwB) (yl hwA) (yl hwB) (yl hwD)
    (y4 hwA) (y4 hwB) (y4 hwD) hKf1 (B'.YkLamNorm_nonneg_ml Q Wt s ν k' ηl d)
    (B'.YkLamNorm_nonneg_ml Q Wt s ν k' ηb a) (B'.YkLamNorm_nonneg_ml Q Wt s ν k' ηb b)
    (B'.YkNorm_nonneg_ml Wt s ν k' ηl d) (B'.YkNorm_nonneg_ml Wt s ν k' ηb b)
    (hX _ _ _) (hX _ _ _) (hX _ _ _) (hX _ _ _) (hX _ _ _) (hX _ _ _) (hX _ _ _) (hX _ _ _)
    (hYF _ _ _) (hYF _ _ _) (hYF _ _ _) (hYF _ _ _) (hYF _ _ _) (hYF _ _ _) (hYF _ _ _)
    (hYF _ _ _)

end MacroStability

/-- **The Young step of (9.77)** (scalar form): if
`P ≤ C(S L² + (N_d + Y_D)(L_a + L_b)L + (Y_{D,4}P_l + Y_D P_4)L)` with `C S ≤ u`,
`P_l ≤ K_b ε^{1/2−ℓ}`, `P_4 ≤ K_b ε^{2/3−ℓ}`, `N_d + Y_D ≤ K_b(√E + m)`, `Y_D ≤ K_b(√E + m)`,
`Y_{D,4} ≤ K_b(x + m)`, then, for `0 < ε ≤ 1`, `u > 0`, with `K = 2C²K_b²(1 + K_b²)/u`,
`ε⁻¹P ≤ 2u ε⁻¹L² + K((ε⁻¹(L_a² + L_b²) + ε^{1/3−4ℓ})(E + m²) + ε^{−2ℓ}(x² + m²))`. -/
theorem inv_mul_le_two_mul_inv_mul_sq_add_df {ε u C Kb P S L Nd YD YD4 La Lb Pl P4 E x m : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 < u) (hC : 0 ≤ C) (hKb : 0 ≤ Kb) (hNd : 0 ≤ Nd)
    (hYD : 0 ≤ YD) (hYD4 : 0 ≤ YD4) (hPl : 0 ≤ Pl) (hP4 : 0 ≤ P4)
    (hE : 0 ≤ E) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hP : P ≤ C * (S * L ^ 2 + (Nd + YD) * (La + Lb) * L + (YD4 * Pl + YD * P4) * L))
    (hS : C * S ≤ u) (hPlb : Pl ≤ Kb * ε ^ (1 / 2 - ell)) (hP4b : P4 ≤ Kb * ε ^ (2 / 3 - ell))
    (hNdb : Nd + YD ≤ Kb * (√E + m)) (hYDb : YD ≤ Kb * (√E + m)) (hYD4b : YD4 ≤ Kb * (x + m)) :
    ε⁻¹ * P ≤ 2 * u * (ε⁻¹ * L ^ 2) + 2 * C ^ 2 * Kb ^ 2 * (1 + Kb ^ 2) / u *
      ((ε⁻¹ * (La ^ 2 + Lb ^ 2) + ε ^ (1 / 3 - 4 * ell)) * (E + m ^ 2) +
        ε ^ (-(2 * ell)) * (x ^ 2 + m ^ 2)) := by
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have hsE : √E ^ 2 = E := Real.sq_sqrt hE
  have hsE0 : 0 ≤ √E := Real.sqrt_nonneg E
  obtain ⟨a, ha⟩ : ∃ a, a = ε ^ (1 / 2 - ell) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ε ^ (2 / 3 - ell) := ⟨_, rfl⟩
  rw [← ha] at hPlb
  rw [← hb] at hP4b
  have ha0 : 0 ≤ a := ha ▸ Real.rpow_nonneg hε.le _
  have hb0 : 0 ≤ b := hb ▸ Real.rpow_nonneg hε.le _
  have ha2 : a ^ 2 = ε ^ (1 - 2 * ell) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
  have hb2 : b ^ 2 = ε ^ (4 / 3 - 2 * ell) := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; ring_nf
  obtain ⟨e1, he1⟩ : ∃ e, e = ε ^ (1 - 2 * ell) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e, e = ε ^ (4 / 3 - 2 * ell) := ⟨_, rfl⟩
  have hp1 : ε⁻¹ * e1 = ε ^ (-(2 * ell)) := by
    rw [he1, ← Real.rpow_neg_one, ← Real.rpow_add hε]; ring_nf
  have hp2 : ε⁻¹ * e2 ≤ ε ^ (1 / 3 - 4 * ell) := by
    rw [he2, ← Real.rpow_neg_one, ← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num [ell])
  rw [← he1] at ha2
  rw [← he2] at hb2
  have he10 : 0 ≤ e1 := by rw [← ha2]; positivity
  have he20 : 0 ≤ e2 := by rw [← hb2]; positivity
  -- the two groups
  obtain ⟨G, hG⟩ : ∃ G, G = (Nd + YD) * (La + Lb) := ⟨_, rfl⟩
  obtain ⟨Mq, hMq⟩ : ∃ M, M = C * (YD4 * Pl + YD * P4) := ⟨_, rfl⟩
  have hMq0 : 0 ≤ Mq := by rw [hMq]; positivity
  have hP' : P ≤ C * S * L ^ 2 + C * G * L + Mq * L := by
    have : C * (S * L ^ 2 + (Nd + YD) * (La + Lb) * L + (YD4 * Pl + YD * P4) * L) =
        C * S * L ^ 2 + C * G * L + Mq * L := by rw [hMq, hG]; ring
    rw [← this]; exact hP
  -- Young: `qL ≤ (u/2)L² + (1/(2u))q²`
  have young : ∀ q : ℝ, q * L ≤ u / 2 * L ^ 2 + 1 / (2 * u) * q ^ 2 := fun q => by
    have e : u / 2 * L ^ 2 + 1 / (2 * u) * q ^ 2 - q * L = (u * L - q) ^ 2 / (2 * u) := by
      field_simp; ring
    have : 0 ≤ (u * L - q) ^ 2 / (2 * u) := by positivity
    linarith
  have yG := young (C * G)
  have yM := young Mq
  -- `(CG)² ≤ 4C²K_b²(E + m²)(L_a² + L_b²)`
  have hG2 : (C * G) ^ 2 ≤ 4 * C ^ 2 * Kb ^ 2 * ((La ^ 2 + Lb ^ 2) * (E + m ^ 2)) := by
    have h1 : (Nd + YD) ^ 2 ≤ (Kb * (√E + m)) ^ 2 := pow_le_pow_left₀ (by positivity) hNdb 2
    have h2 : (√E + m) ^ 2 ≤ 2 * (E + m ^ 2) := by linarith [sq_nonneg (√E - m), hsE]
    have h3 : (La + Lb) ^ 2 ≤ 2 * (La ^ 2 + Lb ^ 2) := by linarith [sq_nonneg (La - Lb)]
    have h4 : (Nd + YD) ^ 2 ≤ Kb ^ 2 * (2 * (E + m ^ 2)) := by
      rw [mul_pow] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    calc (C * G) ^ 2 = C ^ 2 * ((Nd + YD) ^ 2 * (La + Lb) ^ 2) := by rw [hG]; ring
      _ ≤ C ^ 2 * ((Kb ^ 2 * (2 * (E + m ^ 2))) * (2 * (La ^ 2 + Lb ^ 2))) := by gcongr
      _ = _ := by ring
  -- `M² ≤ 4C²K_b⁴(e₁(x² + m²) + e₂(E + m²))`
  have hM2 : Mq ^ 2 ≤ 4 * C ^ 2 * Kb ^ 4 * (e1 * (x ^ 2 + m ^ 2) + e2 * (E + m ^ 2)) := by
    have h1 : YD4 * Pl ≤ Kb * (x + m) * (Kb * a) := mul_le_mul hYD4b hPlb hPl (by positivity)
    have h2 : YD * P4 ≤ Kb * (√E + m) * (Kb * b) := mul_le_mul hYDb hP4b hP4 (by positivity)
    have h3 : Mq ≤ C * Kb ^ 2 * ((x + m) * a + (√E + m) * b) := by
      rw [hMq]
      calc C * (YD4 * Pl + YD * P4) ≤ C * (Kb * (x + m) * (Kb * a) + Kb * (√E + m) * (Kb * b)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC
        _ = _ := by ring
    have h4 : ((x + m) * a + (√E + m) * b) ^ 2 ≤
        2 * ((x + m) ^ 2 * a ^ 2) + 2 * ((√E + m) ^ 2 * b ^ 2) := by
      linarith [sq_nonneg ((x + m) * a - (√E + m) * b)]
    have h5 : (x + m) ^ 2 ≤ 2 * (x ^ 2 + m ^ 2) := by linarith [sq_nonneg (x - m)]
    have h6 : (√E + m) ^ 2 ≤ 2 * (E + m ^ 2) := by linarith [sq_nonneg (√E - m), hsE]
    calc Mq ^ 2 ≤ (C * Kb ^ 2 * ((x + m) * a + (√E + m) * b)) ^ 2 :=
          pow_le_pow_left₀ hMq0 h3 2
      _ = C ^ 2 * Kb ^ 4 * ((x + m) * a + (√E + m) * b) ^ 2 := by ring
      _ ≤ C ^ 2 * Kb ^ 4 * (2 * ((x + m) ^ 2 * a ^ 2) + 2 * ((√E + m) ^ 2 * b ^ 2)) := by
          gcongr
      _ ≤ C ^ 2 * Kb ^ 4 * (2 * ((2 * (x ^ 2 + m ^ 2)) * a ^ 2) +
          2 * ((2 * (E + m ^ 2)) * b ^ 2)) := by gcongr
      _ = _ := by rw [ha2, hb2]; ring
  -- combine
  have hKa : 2 * C ^ 2 * Kb ^ 2 / u ≤ 2 * C ^ 2 * Kb ^ 2 * (1 + Kb ^ 2) / u :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (by linarith [sq_nonneg Kb])) hu.le
  have hKb : 2 * C ^ 2 * Kb ^ 4 / u ≤ 2 * C ^ 2 * Kb ^ 2 * (1 + Kb ^ 2) / u :=
    div_le_div_of_nonneg_right (by
      have : 2 * C ^ 2 * Kb ^ 2 * (1 + Kb ^ 2) = 2 * C ^ 2 * Kb ^ 2 + 2 * C ^ 2 * Kb ^ 4 := by
        ring
      rw [this]; linarith [sq_nonneg C, sq_nonneg Kb, mul_nonneg (sq_nonneg C) (sq_nonneg Kb)])
      hu.le
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * C ^ 2 * Kb ^ 2 * (1 + Kb ^ 2) / u := ⟨_, rfl⟩
  rw [← hK]
  have hEm : 0 ≤ E + m ^ 2 := by positivity
  have hxm : 0 ≤ x ^ 2 + m ^ 2 := by positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hcG : 1 / (2 * u) * (C * G) ^ 2 ≤ K * ((La ^ 2 + Lb ^ 2) * (E + m ^ 2)) := by
    have hq : 0 ≤ (La ^ 2 + Lb ^ 2) * (E + m ^ 2) := by positivity
    calc 1 / (2 * u) * (C * G) ^ 2
        ≤ 1 / (2 * u) * (4 * C ^ 2 * Kb ^ 2 * ((La ^ 2 + Lb ^ 2) * (E + m ^ 2))) := by gcongr
      _ = 2 * C ^ 2 * Kb ^ 2 / u * ((La ^ 2 + Lb ^ 2) * (E + m ^ 2)) := by field_simp; ring
      _ ≤ K * ((La ^ 2 + Lb ^ 2) * (E + m ^ 2)) := by
          exact mul_le_mul_of_nonneg_right (hK ▸ hKa) hq
  have hcM : 1 / (2 * u) * Mq ^ 2 ≤ K * (e1 * (x ^ 2 + m ^ 2) + e2 * (E + m ^ 2)) := by
    have hq : 0 ≤ e1 * (x ^ 2 + m ^ 2) + e2 * (E + m ^ 2) := by positivity
    calc 1 / (2 * u) * Mq ^ 2 ≤ 1 / (2 * u) * (4 * C ^ 2 * Kb ^ 4 *
          (e1 * (x ^ 2 + m ^ 2) + e2 * (E + m ^ 2))) := by gcongr
      _ = 2 * C ^ 2 * Kb ^ 4 / u * (e1 * (x ^ 2 + m ^ 2) + e2 * (E + m ^ 2)) := by
          field_simp; ring
      _ ≤ K * (e1 * (x ^ 2 + m ^ 2) + e2 * (E + m ^ 2)) := by
          exact mul_le_mul_of_nonneg_right (hK ▸ hKb) hq
  have hSL : C * S * L ^ 2 ≤ u * L ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg L)
  have hsum : P ≤ 2 * u * L ^ 2 + K * ((La ^ 2 + Lb ^ 2) * (E + m ^ 2)) +
      K * (e1 * (x ^ 2 + m ^ 2) + e2 * (E + m ^ 2)) := by
    linarith
  have h := mul_le_mul_of_nonneg_left hsum hεi.le
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp2 hEm) hK0
  have h1 : ε⁻¹ * (K * (e1 * (x ^ 2 + m ^ 2))) = K * (ε ^ (-(2 * ell)) * (x ^ 2 + m ^ 2)) := by
    rw [← hp1]; ring
  linear_combination h + h3 + h1

end KineticTheory.Implosion

end

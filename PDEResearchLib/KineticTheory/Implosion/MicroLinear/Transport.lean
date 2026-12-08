import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Helpers
import PDEResearchLib.KineticTheory.Implosion.Spaces.DerivDM

/-!
# §6.1, §6.3: the micro equation and the transport operator

`eps`, `lamEta`, `Lmic`, `CollisionYEstimates`; the transport
estimates `transport_ibp`, `transport_estimate`, `dM_estimate` (Lemma 6.6, (6.12)–(6.13));
helpers for Theorem 6.3. (`transport_term_ge` and `transport_estimate_k`, Corollary 6.7, are in
`TransportK.lean`.)
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

open PDEResLib (bracket bracket_pos bracket_sq continuous_bracket norm_le_bracket one_le_bracket)

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-- The self-similar Knudsen number `ε_s = ε₀ e^{−ωs}` (2.11a), (2.43). -/
def eps (ε₀ s : ℝ) : ℝ := ε₀ * Real.exp (-(omega Q.γ B.r * s))

/-- `λ_η = (c̄_x/4)(η̄ − η)` (2.42c), (4.5b). -/
def lamEta (η : ℝ) : ℝ := B.cx / 4 * (etaBar B.r - η)

/-- The linear micro operator (6.7a), **corrected**:
`L_mic g = ε_s⁻¹ L_M g − (T + d_M − (3/2)c̄_v) g + P_M[(V·∇_X − d̃_M) g]`.

BCGJVY (6.4)/(6.7a) print `P_M[(V·∇_X − 2d_M − d̃_M) g]`. Combining Lemma C.10 (1) with
`P_m(d_M F̃) = d_M F̃_m + P_m[d_M F̃_M] − P_M[d_M F̃_m]`, the `P_M`-term on `F̃_m` is
`−P_M[(V·∇_X − d̃_M)F̃_m]` (the `d_M` contributions cancel); the forcing term
`P_m[(V·∇_X + 2d_M + d̃_M)F̃_M]` (`macroForcing`) is as printed. With the printed coefficient,
Lemma 6.2 is false. -/
def Lmic (ε₀ s : ℝ) (g : PhaseFn) : PhaseFn := fun X V =>
  (B.eps Q ε₀ s)⁻¹ * B.linColl Q s g X V -
    (B.transport g X V + (B.dM s X V - 3 / 2 * B.cv) * g X V) +
    B.projMacro s (fun Y W => freeTransport g Y W - B.dMtilde s Y W * g Y W) X V

/-- The macro forcing `P_m[(V·∇_X + 2d_M + d̃_M) F̃_M]` of (6.7b). -/
def macroForcing (s : ℝ) (FMt : PhaseFn) : PhaseFn :=
  B.projMicro s fun Y W => freeTransport FMt Y W + (2 * B.dM s Y W + B.dMtilde s Y W) * FMt Y W

/-- The error forcing `P_m[M₁^{−1/2} E_M]` of (6.7b). -/
def errorForcing (s : ℝ) : PhaseFn :=
  B.projMicro s fun Y W => (√(B.M1 s Y W))⁻¹ * B.errorM s Y W

/-- **The `Y`-norm estimates of the operator-specific part** consumed by the framework.

* `hk_coercive`: BCGJVY Lemma 6.5 (from Lemma 6.4 = `CollisionOperator.coercive` and the
  commutator of `D_{α,β}` with `L_M`).
* `nonlinear`: BCGJVY Theorem 8.1, (8.2a)–(8.2b), with `k_L = 22`, for exponents
  `η, η₁, η₂ ∈ [η_, η̄]`, `η₁ + η₂ ≥ η + η̄`, where `η_ < η̄` is the decay exponent of (8.1).
* `nonlinear_macro`, `nonlinear_macro'`: BCGJVY Theorem 8.1, (8.4a)–(8.4b), the bounds for a
  macroscopic second argument `g = P_M g` and `k ≥ k_L`. (Added 2026-11-16: the macro–macro
  term `ε_s⁻¹⟨N(F̃_M, F̃_M), F̃_m⟩_{Y^{2k+2}_{η_}}` of (9.54) in Proposition 9.5 is `O(ε_s)` only
  through the low-order factor `‖F̃_M‖_{Y^{k−4}}` of (8.4b); with (8.2) alone the forcing is
  `δ^{2ℓ}ε_s^{−2ℓ} ≫ ε_s` and (9.58a) fails. Landau: `nonlinear_macro`, `nonlinear_macro'` in
  `KineticTheory/Equations/Landau/Implosion/CollisionEnergy.lean`.)

Constants are uniform over the siblings of `B` (all `R₀ ≥ 1`) and `s ≥ 0`. -/
structure CollisionYEstimates where
  /-- The coercivity constant `C̄_γ` (Lemma 6.4). -/
  Cγ : ℝ
  /-- `Cγ` is positive. -/
  Cγ_pos : 0 < Cγ
  /-- BCGJVY Lemma 6.5. -/
  hk_coercive : ∀ (k : ℕ) (η : ℝ), ∃ νk : ℝ, 0 < νk ∧ νk ≤ 1 ∧ ∀ ν, 0 < ν → ν ≤ νk →
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      B'.YkInner Wt s ν k η (B'.linColl Q s g) g ≤
        -(Cγ / 4) * (B'.YkLamNormSq Q Wt s ν k η g).toReal +
          Cγ * (B'.YkLamNormSq Q Wt s ν k η (B'.projMacro s g)).toReal
  /-- The decay exponent `η_` of (8.1): `η_ < η̄`, `η̄ − η_ ≤ (1 + ω) r/2`. -/
  etaLow : ℝ
  /-- `etaLow` is strictly less than `etaBar B.r`. -/
  etaLow_lt : etaLow < etaBar B.r
  /-- `etaBar B.r - etaLow` is bounded above by `(1 + omega Q.γ B.r) * B.r / 2`. -/
  etaLow_ge : etaBar B.r - etaLow ≤ (1 + omega Q.γ B.r) * B.r / 2
  /-- BCGJVY Theorem 8.1, (8.2a)–(8.2b). -/
  nonlinear : ∀ (ν : ℝ), 0 < ν → ν ≤ 1 → ∀ (k : ℕ) (η η₁ η₂ : ℝ),
    η ∈ Icc etaLow (etaBar B.r) → η₁ ∈ Icc etaLow (etaBar B.r) →
    η₂ ∈ Icc etaLow (etaBar B.r) → η + etaBar B.r ≤ η₁ + η₂ →
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h →
      |B'.YkInner Wt s ν k η (B'.nonlinColl Q s f g) h| ≤
        C * B'.YkNorm Wt s ν (max k 22) η₁ f * B'.YkLamNorm Q Wt s ν k η₂ g *
          B'.YkLamNorm Q Wt s ν k η h
  /-- BCGJVY Theorem 8.1, (8.4a): for `g = P_M g` and `k ≥ k_L = 22`,
  `|⟨N(f, g), h⟩_{Y^k_η}| ≲_k ‖f‖_{Y^k_{Λ,η₁}} ‖g‖_{Y^k_{η₂}} ‖h‖_{Y^k_{Λ,η}}`. -/
  nonlinear_macro : ∀ (ν : ℝ), 0 < ν → ν ≤ 1 → ∀ (k : ℕ) (η η₁ η₂ : ℝ), 22 ≤ k →
    η ∈ Icc etaLow (etaBar B.r) → η₁ ∈ Icc etaLow (etaBar B.r) →
    η₂ ∈ Icc etaLow (etaBar B.r) → η + etaBar B.r ≤ η₁ + η₂ →
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular η₁ f →
      IsPhaseRegular η₂ g → IsPhaseRegular η h → B'.projMacro s g = g →
      |B'.YkInner Wt s ν k η (B'.nonlinColl Q s f g) h| ≤
        C * B'.YkLamNorm Q Wt s ν k η₁ f * B'.YkNorm Wt s ν k η₂ g *
          B'.YkLamNorm Q Wt s ν k η h
  /-- BCGJVY Theorem 8.1, (8.4b) as printed: for `g = P_M g`, `k ≥ k_L = 22` and `η ∈ [η_, η̄]`,
  `|⟨N(f, g), h⟩_{Y^k_η}| ≲_k (‖f‖_{Y^{k−4}_{η_}} ‖g‖_{Y^k_{η_}} +
  ‖f‖_{Y^k_{η_}} ‖g‖_{Y^{k−4}_{η_}}) ‖h‖_{Y^k_{Λ,η}}`, with `f`, `g` at the lower weight `η_`
  (2026-11-17: an earlier transcription put `f`, `g` at `η`; the paper's exponent condition
  `2η_ ≥ η + η̄ − r(1 + ω)` is (8.1)). -/
  nonlinear_macro' : ∀ (ν : ℝ), 0 < ν → ν ≤ 1 → ∀ (k : ℕ) (η : ℝ), 22 ≤ k →
    η ∈ Icc etaLow (etaBar B.r) →
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f g h, IsPhaseRegular etaLow f →
      IsPhaseRegular etaLow g → IsPhaseRegular η h → B'.projMacro s g = g →
      |B'.YkInner Wt s ν k η (B'.nonlinColl Q s f g) h| ≤
        C * (B'.YkNorm Wt s ν (k - 4) etaLow f * B'.YkNorm Wt s ν k etaLow g +
          B'.YkNorm Wt s ν k etaLow f * B'.YkNorm Wt s ν (k - 4) etaLow g) *
          B'.YkLamNorm Q Wt s ν k η h

/-! ### §6.3: the transport operator -/

/-- **BCGJVY Lemma 6.6, (6.12)**: `−⟨(T − (3/2)c̄_v) g, g⟩_{Y_η} ≤ (c̄_x/2)(η − η̄)‖g‖²_{Y_η} +
C ‖g‖_{Y_η} ‖g‖_{Y_{Λ,η}}`. -/
theorem transport_estimate (hQ : TransportAdmissible Q B.r) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      -B'.YkInner Wt s 1 0 η (fun X V => B'.transport g X V - 3 / 2 * B.cv * g X V) g ≤
        B.cx / 2 * (η - etaBar B.r) * (B'.YkNorm Wt s 1 0 η g) ^ 2 +
          C * B'.YkNorm Wt s 1 0 η g * B'.YkLamNorm Q Wt s 1 0 η g := by
  obtain ⟨C4, hC4⟩ := B.lam_interp_linear Q hQ
  obtain ⟨C3, hC3, hI⟩ := lintegral_lam_rpow_le_real Q Wt
  have hr : B.r ≠ 0 := by have := B.P.one_lt_r; simp only [Background.r]; positivity
  have hcx : 0 ≤ B.cx := by
    have := B.P.one_lt_r; simp only [Background.cx, Background.r]; positivity
  set K₁ := |η| * (B.cx + 1) * |C4|
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨1 / 2 * (K₁ * C3 ^ (1 / 2 : ℝ)), fun B' hB s hs g hg => ?_⟩
  have hrr : B'.r = B.r := by simp only [Background.r, hB.1]
  have hcv : B.cv = B'.cv := by simp only [Background.cv, hrr]
  have hcx' : B.cx = B'.cx := by simp only [Background.cx, hrr]
  rw [YkInner_zero_ml, hcv, B'.transport_ibp hg]
  -- split the coefficient into `c̄_x(η − η̄)` and a remainder `b = O(⟨X⟩⁻¹(1 + |V|))`
  have hw : ∀ X : Vel 3, 0 ≤ bracket X ^ η := fun X => Real.rpow_nonneg (bracket_pos X).le _
  set b : PhaseFn := fun X V => -(η * B.cx) / bracket X ^ 2 + η * (⟪V, X⟫ /
      bracket X ^ 2) with hbdef
  have hsplit : ∀ (X : Vel 3) V, bracket X ^ η * ((6 * B'.cv + 3 * B'.cx +
      η * B'.cx * (‖X‖ ^ 2 / bracket X ^ 2) + η * (⟪V, X⟫ / bracket X ^ 2)) * g X V ^ 2) =
      B.cx * (η - etaBar B.r) * (bracket X ^ η * g X V ^ 2) +
        bracket X ^ η * (b X V * g X V ^ 2) := by
    intro X V
    have hj : bracket X ^ 2 ≠ 0 := by have := bracket_pos X; positivity
    have he := cx_mul_etaBar hr
    have hX : ‖X‖ ^ 2 / bracket X ^ 2 = 1 - 1 / bracket X ^ 2 := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hj, bracket_sq]; ring
    rw [← hcv, ← hcx', hX]
    linear_combination (bracket X ^ η * g X V ^ 2) * he
  simp_rw [hsplit]
  -- integrability
  have hjc : Continuous fun p : Vel 3 × Vel 3 => bracket p.1 ^ η :=
    (continuous_bracket.rpow_const fun X => Or.inl (bracket_pos X).ne').comp continuous_fst
  have hc0 : Continuous fun p : Vel 3 × Vel 3 => bracket p.1 ^ η * g p.1 p.2 ^ 2 :=
    hjc.mul (hg.1.continuous.pow 2)
  have hbc : Continuous fun p : Vel 3 × Vel 3 => b p.1 p.2 := by
    have hj2 : Continuous fun p : Vel 3 × Vel 3 => bracket p.1 ^ 2 :=
      (continuous_bracket.comp continuous_fst).pow 2
    have hj0 : ∀ p : Vel 3 × Vel 3, bracket p.1 ^ 2 ≠ 0 := fun p => by
      have := bracket_pos p.1; positivity
    exact (continuous_const.div hj2 hj0).add (continuous_const.mul
      ((continuous_snd.inner continuous_fst).div hj2 hj0))
  have hb : ∀ (X : Vel 3) V, |b X V| ≤ |η| * (B.cx + ‖V‖) * (bracket X)⁻¹ := by
    intro X V
    have hj := bracket_pos X
    have hj1 := one_le_bracket X
    have hX := norm_le_bracket X
    have hj2 : 0 < bracket X ^ 2 := by positivity
    have hin : |⟪V, X⟫| ≤ ‖V‖ * ‖X‖ := abs_real_inner_le_norm V X
    have hinv : 1 / bracket X ^ 2 ≤ (bracket X)⁻¹ := by
      rw [div_le_iff₀ hj2, sq, ← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]; exact hj1
    have hinv2 : ‖X‖ / bracket X ^ 2 ≤ (bracket X)⁻¹ := by
      rw [div_le_iff₀ hj2, sq, ← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]; exact hX
    calc |b X V| ≤ |η| * B.cx * (1 / bracket X ^ 2) + |η| * ‖V‖ * (‖X‖ / bracket X ^ 2) := by
          simp only [hbdef]
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hcx, abs_of_pos hj2, abs_mul, abs_div,
            abs_of_pos hj2]
          have : |⟪V, X⟫| / bracket X ^ 2 ≤ ‖V‖ * ‖X‖ / bracket X ^ 2 := by gcongr
          have h2 : |η| * (|⟪V, X⟫| / bracket X ^ 2) ≤ |η| * (‖V‖ * ‖X‖ / bracket X ^ 2) :=
              by gcongr
          calc |η| * B.cx / bracket X ^ 2 + |η| * (|⟪V, X⟫| / bracket X ^ 2)
              ≤ |η| * B.cx / bracket X ^ 2 + |η| * (‖V‖ * ‖X‖ / bracket X ^ 2) := by linarith
            _ = _ := by ring
      _ ≤ |η| * B.cx * (bracket X)⁻¹ + |η| * ‖V‖ * (bracket X)⁻¹ := by gcongr
      _ = |η| * (B.cx + ‖V‖) * (bracket X)⁻¹ := by ring
  have hfin1 : ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ η * bracket V * g X V ^ 2) < ⊤ := by
    have h := hg.2 0 0 1
    simpa [FMAux.miabs_zero, pdXV_zero_ml] using h
  have hi0 := integrable_uncurry_of_lintegral (F := fun X V => bracket X ^ η * g X V ^ 2) hc0 (by
    simp_rw [abs_of_nonneg (mul_nonneg (hw _) (sq_nonneg _)), ← YNormSq_eq_lintegral]
    exact YNormSq_lt_top_ml hg)
  have hbV : ∀ (X : Vel 3) V, |bracket X ^ η * (b X V * g X V ^ 2)| ≤
      (|η| * (B.cx + 1)) * (bracket X ^ η * bracket V * g X V ^ 2) := by
    intro X V
    rw [abs_mul, abs_mul, abs_of_nonneg (hw X), abs_of_nonneg (sq_nonneg (g X V))]
    have h1 : |b X V| ≤ |η| * (B.cx + 1) * bracket V := by
      refine (hb X V).trans ?_
      have hinv : (bracket X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_bracket X)
      have hV1 := one_le_bracket V
      have hV2 := norm_le_bracket V
      calc |η| * (B.cx + ‖V‖) * (bracket X)⁻¹ ≤ |η| * (B.cx + ‖V‖) * 1 := by gcongr
        _ ≤ |η| * (B.cx + 1) * bracket V := by
          rw [mul_one, mul_assoc]; gcongr; nlinarith
    calc bracket X ^ η * (|b X V| * g X V ^ 2)
        ≤ bracket X ^ η * (|η| * (B.cx + 1) * bracket V * g X V ^ 2) := by
          gcongr; exact hw X
      _ = _ := by ring
  have hib := integrable_uncurry_of_lintegral
    (F := fun X V => bracket X ^ η * (b X V * g X V ^ 2))
    (hjc.mul (hbc.mul (hg.1.continuous.pow 2))) (by
    refine lt_of_le_of_lt (lintegral_mono fun X => lintegral_mono fun V =>
      ENNReal.ofReal_le_ofReal (hbV X V)) ?_
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |η| * (B.cx + 1))]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin1)
  rw [integral_integral_add (F := fun X V => B.cx * (η - etaBar B.r) * (bracket X ^ η * g X V ^ 2))
    (hi0.const_mul _) hib]
  have hK : ∫ X, ∫ V, B.cx * (η - etaBar B.r) * (bracket X ^ η * g X V ^ 2) =
      B.cx * (η - etaBar B.r) * ∫ X, ∫ V, bracket X ^ η * g X V ^ 2 := by
    rw [← integral_const_mul]; congr 1; funext X; exact integral_const_mul _ _
  rw [hK, integral_integral_sq_eq hg]
  -- the remainder
  set R := ∫ X, ∫ V, bracket X ^ η * (b X V * g X V ^ 2)
  have hR : |R| ≤ K₁ * C3 ^ (1 / 2 : ℝ) * B'.YkNorm Wt s 1 0 η g *
      B'.YkLamNorm Q Wt s 1 0 η g := by
    have h1 := ofReal_abs_integral_integral_le' fun X V => bracket X ^ η * (b X V * g X V ^ 2)
    have h2 : ∫⁻ X, ∫⁻ V, ENNReal.ofReal |bracket X ^ η * (b X V * g X V ^ 2)| ≤
        ENNReal.ofReal K₁ * ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
          ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ (1 / 2 : ℝ) * g X V ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun X => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hK₁, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun V => ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hK₁ (hw X))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hw X), abs_of_nonneg (sq_nonneg (g X V))]
      have hL := hC4 B' hB s hs X V
      rw [Real.rpow_neg_one] at hL
      have hj := bracket_pos X
      have hcs := (B'.Cs_pos s X).le
      have hjv := (bracket_pos (B'.Vring s X V)).le
      have hbL : |b X V| ≤ K₁ * B'.Lam Q s X V ^ (1 / 2 : ℝ) := by
        refine (hb X V).trans ?_
        have hk : (B.cx + ‖V‖) * (bracket X)⁻¹ ≤
            (B.cx + 1) * ((bracket X)⁻¹ * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V))) := by
          have hn := norm_nonneg V
          have hi := inv_pos.mpr hj
          have : B.cx + ‖V‖ ≤ (B.cx + 1) * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) := by
            nlinarith [mul_nonneg hcs hjv]
          calc (B.cx + ‖V‖) * (bracket X)⁻¹
              ≤ (B.cx + 1) * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) * (bracket X)⁻¹ := by
                gcongr
            _ = _ := by ring
        have hcx1 : 0 ≤ B.cx + 1 := by linarith
        have hLn := Real.rpow_nonneg (B'.Lam_nonneg_ml Q s X V) (1 / 2 : ℝ)
        calc |η| * (B.cx + ‖V‖) * (bracket X)⁻¹ = |η| * ((B.cx + ‖V‖) * (bracket X)⁻¹) := by ring
          _ ≤ |η| * ((B.cx + 1) * (|C4| * B'.Lam Q s X V ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left (hL.trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) hLn)) hcx1)) (abs_nonneg η)
          _ = _ := by ring
      calc bracket X ^ η * (|b X V| * g X V ^ 2)
          ≤ bracket X ^ η * (K₁ * B'.Lam Q s X V ^ (1 / 2 : ℝ) * g X V ^ 2) := by
            gcongr
        _ = _ := by ring
    have h3 := (h1.trans h2).trans (mul_le_mul_of_nonneg_left
      (hI B' s η (1 / 2) hs (by norm_num) (by norm_num) g hg) zero_le)
    rw [← ENNReal.ofReal_mul hK₁, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK₁ (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hC3.le _)
        (Real.rpow_nonneg (B'.YkNorm_nonneg_ml Wt _ _ _ _ _) _))
      (Real.rpow_nonneg (B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _) _)))] at h3
    refine h3.trans (le_of_eq ?_)
    norm_num
    ring
  rw [YkNorm, YkNormSq_zero_ml] at hR
  rw [YkNorm, YkNormSq_zero_ml, Real.sq_sqrt ENNReal.toReal_nonneg, hcx']
  linarith [le_abs_self R]

/-- **BCGJVY Lemma 6.6, (6.13)**: `|⟨d_M g, g⟩_{Y_η}| ≲ ‖g‖^{2(1−θ)}_{Y_η} ‖g‖^{2θ}_{Y_{Λ,η}}`. -/
theorem dM_estimate (hQ : TransportAdmissible Q B.r) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      |B'.YkInner Wt s 1 0 η (fun X V => B'.dM s X V * g X V) g| ≤
        C * B'.YkNorm Wt s 1 0 η g ^ (2 * (1 - Q.theta)) *
          B'.YkLamNorm Q Wt s 1 0 η g ^ (2 * Q.theta) := by
  have hg3 := hQ.three_lt_gain
  have hθ0 : 0 < Q.theta := div_pos (by norm_num) (by linarith)
  have hθ1 : Q.theta < 1 := by rw [CollisionOperator.theta, div_lt_one (by linarith)]; exact hg3
  obtain ⟨C1, hC1⟩ := B.deriv_dM_le Wt 0 0
  obtain ⟨C2, hC2⟩ := B.lam_interp_cubic Q hQ
  obtain ⟨C3, hC3, hI⟩ := lintegral_lam_rpow_le_real Q Wt
  refine ⟨|C1| * |C2| * |C2| * C3 ^ Q.theta, fun B' hB s hs g hg => ?_⟩
  -- the pointwise bound `|d_M| ≤ K Λ^θ`
  have hpt : ∀ X V, |B'.dM s X V| ≤ |C1| * |C2| * |C2| * B'.Lam Q s X V ^ Q.theta := by
    intro X V
    have h1 := (hC1 B' hB s hs X V).1
    rw [FMAux.Dab_zero, mul_assoc] at h1
    obtain ⟨h2, h3⟩ := hC2 B' hB s hs X V
    have hA : 0 ≤ bracket X ^ (-B.r) * bracket (B'.Vring s X V) ^ 3 :=
      mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (pow_nonneg (bracket_pos _).le _)
    have hB0 : 0 ≤ bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_pos X).le _) (B'.Cs_pos s X).le)
        (pow_nonneg (bracket_pos _).le _)
    have hL0 : 0 ≤ B'.Lam Q s X V ^ (3 / Q.gain) := Real.rpow_nonneg (B'.Lam_nonneg_ml Q s X V) _
    have e1 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) hA)
    have e2 := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) hB0)
    have e3 := h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) hL0)
    have e4 := e1.trans (mul_le_mul_of_nonneg_left (e2.trans
      (mul_le_mul_of_nonneg_left e3 (abs_nonneg C2))) (abs_nonneg C1))
    unfold CollisionOperator.theta
    linarith
  set K := |C1| * |C2| * |C2|
  have hK : 0 ≤ K := by positivity
  rw [YkInner_zero_ml]
  have hmain := ofReal_abs_integral_integral_le (fun X => Real.rpow_nonneg (bracket_pos X).le η)
    fun X V => B'.dM s X V * g X V * g X V
  have hmono : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal |B'.dM s X V * g X V * g X V| ≤
      ENNReal.ofReal K * ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ Q.theta * g X V ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun X => ?_
    calc ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal |B'.dM s X V * g X V * g X V|
        ≤ ENNReal.ofReal (bracket X ^ η) *
            ∫⁻ V, ENNReal.ofReal K * ENNReal.ofReal (B'.Lam Q s X V ^ Q.theta * g X V ^ 2) := by
          gcongr with V
          rw [← ENNReal.ofReal_mul hK]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul, abs_mul, mul_assoc, ← sq, sq_abs, ← mul_assoc]
          gcongr
          exact hpt X V
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
  have hfin := (hmain.trans hmono).trans
    (mul_le_mul_of_nonneg_left (hI B' s η Q.theta hs hθ0 hθ1 g hg) zero_le)
  rw [← ENNReal.ofReal_mul hK, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hC3.le _) (Real.rpow_nonneg (B'.YkNorm_nonneg_ml Wt _ _ _ _ _) _))
    (Real.rpow_nonneg (B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _) _)))] at hfin
  refine hfin.trans (le_of_eq ?_)
  ring

/-! ### Helpers for Theorem 6.3 -/

/-- `B.Dab Wt s α β (0 : PhaseFn)` vanishes. -/
theorem Dab_zero_fn_ml (s : ℝ) (α β : MI) : B.Dab Wt s α β (0 : PhaseFn) = 0 := by
  funext X V; simp [Dab, pdXV_zero_fn_ml]

/-- `‖0‖_{Y^k_{Λ,η}} = 0`. -/
theorem YkLamNormSq_zero_fn (s ν : ℝ) (k : ℕ) (η : ℝ) :
    B.YkLamNormSq Q Wt s ν k η (0 : PhaseFn) = 0 := by
  have h0 : Q.dissNormSq 0 = 0 := by
    have := Q.dissNormSq_smul 0 0
    simpa using this
  have h0' : Q.dissNormSq (fun _ => (0 : ℝ)) = 0 := h0
  simp [YkLamNormSq, YLamNormSq, sigmaNormSq, Dab_zero_fn_ml, h0']

/-- A micro function has vanishing macro part. -/
theorem projMacro_eq_zero_of_micro {s : ℝ} {g : PhaseFn} (hm : B.projMicro s g = g) :
    B.projMacro s g = 0 := by
  funext X V
  have := congrFun (congrFun hm X) V
  simp only [projMicro] at this
  simp only [Pi.zero_apply]
  linarith

/-- **Regularity of weighted derivatives**: `D_{α,β} g` is phase-regular with the same weight
(Leibniz rule; the derivatives of `φ₁^{|α|}` and `C̄_s^{|β|}` are controlled by
`SpatialWeight.deriv_le` and `Cs_deriv_le`, and `∂^{α'}∂^{β'}∂^α∂^β = ∂^{α'+α}∂^{β'+β}` on smooth
functions). -/
theorem isPhaseRegular_Dab {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) {s : ℝ} (hs : 0 ≤ s)
    (α β : MI) : IsPhaseRegular η (B.Dab Wt s α β g) := by
  open PhaseCalc in
  have hgS : Sm g := hg.1
  have hφpos : ∀ X, 0 < Wt.φ X := by
    obtain ⟨c, C, hc, h⟩ := Wt.comparable
    exact fun X => lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (h X).1
  obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
  obtain ⟨cC, K, hcC, hK, hCs⟩ := SpAux.Cs_bounds B
  have hCφ : 0 ≤ Cφ := by
    have h1 := (hφpos 0).trans_le (hφ 0).2
    have h2 := bracket_pos (0 : Vel 3)
    by_contra hn; push Not at hn; nlinarith
  set w : Vel 3 → ℝ := fun X => Wt.φ X ^ α.abs * B.Cs s X ^ β.abs with hw_def
  have hw : ContDiff ℝ ∞ w := (Wt.contDiff.pow _).mul ((SpAux.contDiff_Cs B s).pow _)
  have hD : B.Dab Wt s α β g = mulX w (pdXV α β g) := rfl
  have hW := ((SpAux.symb_phi (SpAux.Adm B) Wt).pow (fun _ X => (hφpos X).le) α.abs).mul
    ((SpAux.symb_Cs B).pow (fun j X => (j.1.Cs_pos j.2 X).le) β.abs)
    (fun _ X => pow_nonneg (hφpos X).le _) (fun j X => pow_nonneg (j.1.Cs_pos j.2 X).le _)
  choose A hA using hW.2
  have hadm : SpAux.Adm B (B, s) := ⟨⟨rfl, rfl⟩, hs⟩
  -- the coefficient bound
  have hcoef : ∀ (t : List (Fin 3)) X, |dXL t w X| ≤
      |A t.length| * (Cφ ^ α.abs * K ^ β.abs) * (bracket X ^ α.abs * (bracket X)⁻¹ ^ t.length) := by
    intro t X
    have hJ := bracket_pos X
    have h1 := (abs_dXL_le hw t X).trans (hA t.length (B, s) hadm X)
    have h2 : Wt.φ X ^ α.abs * B.Cs s X ^ β.abs ≤ (Cφ * bracket X) ^ α.abs * K ^ β.abs := by
      exact mul_le_mul (pow_le_pow_left₀ (hφpos X).le (hφ X).2 _)
        (pow_le_pow_left₀ (B.Cs_pos s X).le ((hCs B ⟨rfl, rfl⟩ s X).2 hs) _)
        (pow_nonneg (B.Cs_pos s X).le _) (pow_nonneg (mul_nonneg hCφ hJ.le) _)
    refine h1.trans ?_
    calc A t.length * (Wt.φ X ^ α.abs * B.Cs s X ^ β.abs) * (bracket X)⁻¹ ^ t.length
        ≤ |A t.length| * ((Cφ * bracket X) ^ α.abs * K ^ β.abs) * (bracket X)⁻¹ ^ t.length := by
          gcongr
          · exact mul_nonneg (pow_nonneg (hφpos X).le _) (pow_nonneg (B.Cs_pos s X).le _)
          · exact le_abs_self _
      _ = _ := by rw [mul_pow]; ring
  have hpS : Sm (pdXV α β g) := by rw [pdXV_eq hgS]; exact hgS.ddLs _
  refine ⟨by rw [hD]; exact hpS.mulX hw, fun a b m => ?_⟩
  set L := ([], lX a) :: partsNE (lX a) with hL
  have hLspec : ∀ p ∈ L, p.1.length + (cnt p.2).abs = a.abs := by
    intro p hp
    have hc : cnt p.1 + cnt p.2 = a := by
      rcases List.mem_cons.1 hp with rfl | hp
      · simp [cnt_nil, cnt_lX]
      · rw [(partsNE_spec _ p hp).2.1, cnt_lX]
    rw [← miabs_cnt, ← miabs_add, hc]
  have hexp : ∀ p ∈ L, ∀ X : Vel 3, bracket X ^ (η + 2 * (a.abs : ℝ)) *
      (bracket X ^ α.abs * (bracket X)⁻¹ ^ p.1.length) ^ 2 =
      bracket X ^ (η + 2 * ((α + cnt p.2).abs : ℝ)) := by
    intro p hp X
    have hJ := bracket_pos X
    have habs := hLspec p hp
    have e1 : (bracket X ^ α.abs * (bracket X)⁻¹ ^ p.1.length) ^ 2 =
        bracket X ^ (((2 * α.abs : ℕ) : ℝ)) / bracket X ^ (((2 * p.1.length : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]; ring
    rw [e1, mul_div_assoc', ← Real.rpow_add hJ, ← Real.rpow_sub hJ, miabs_add]
    congr 1
    have : (a.abs : ℝ) = p.1.length + (cnt p.2).abs := by exact_mod_cast habs.symm
    rw [this]; push_cast; ring
  set N := L.length
  set c : Fin N → ℝ := fun j => (N : ℝ) * (|A L[j.1].1.length| * (Cφ ^ α.abs * K ^ β.abs)) ^ 2
  set f : Fin N → PhaseFn := fun j X V => c j * (bracket X ^ (η + 2 * ((α +
      cnt L[j.1].2).abs : ℝ)) *
    bracket V ^ m * pdXV (α + cnt L[j.1].2) (β + b) g X V ^ 2)
  have hcont : ∀ j : Fin N,
      Continuous fun q : Vel 3 × Vel 3 => pdXV (α + cnt L[j.1].2) (β + b) g q.1 q.2 :=
    fun j => by
      have h : Sm (pdXV (α + cnt L[j.1].2) (β + b) g) := by rw [pdXV_eq hgS]; exact hgS.ddLs _
      exact h.continuous
  refine lintegral_lintegral_lt_top_of_sum_ml Finset.univ f (fun j => ?_) (fun j X V => ?_)
    (fun j _ => ?_) _ (fun X V => ?_)
  · exact continuous_const.mul ((((continuous_bracket.comp continuous_fst).rpow_const
      fun q => Or.inl (bracket_pos _).ne').mul
      ((continuous_bracket.comp continuous_snd).pow m)).mul ((hcont j).pow 2))
  · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Real.rpow_nonneg
      (bracket_pos X).le _) (pow_nonneg (bracket_pos V).le _)) (sq_nonneg _))
  · have hc0 : 0 ≤ c j := by positivity
    have e : ∀ X V, ENNReal.ofReal (f j X V) = ENNReal.ofReal (c j) *
        ENNReal.ofReal (bracket X ^ (η + 2 * ((α + cnt L[j.1].2).abs : ℝ)) *
          bracket V ^ m * pdXV (α + cnt L[j.1].2) (β + b) g X V ^ 2) :=
      fun X V => ENNReal.ofReal_mul hc0
    simp_rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg.2 _ _ m)
  · rw [hD, pdXV_mulX_pdXV_ml hw hgS α β a b X V]
    have hJ := bracket_pos X
    have hW0 : 0 ≤ bracket X ^ (η + 2 * (a.abs : ℝ)) * bracket V ^ m :=
      mul_nonneg (Real.rpow_nonneg hJ.le _) (pow_nonneg (bracket_pos V).le _)
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun j => dXL L[j.1].1 w X * pdXV (α + cnt L[j.1].2) (β + b) g X V)
    rw [Finset.card_univ, Fintype.card_fin] at hsq
    calc bracket X ^ (η + 2 * (a.abs : ℝ)) * bracket V ^ m * (∑ j : Fin N,
          dXL L[j.1].1 w X * pdXV (α + cnt L[j.1].2) (β + b) g X V) ^ 2
        ≤ bracket X ^ (η + 2 * (a.abs : ℝ)) * bracket V ^ m * (N * ∑ j : Fin N,
          (dXL L[j.1].1 w X * pdXV (α + cnt L[j.1].2) (β + b) g X V) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hW0
      _ ≤ bracket X ^ (η + 2 * (a.abs : ℝ)) * bracket V ^ m * (N * ∑ j : Fin N,
          ((|A L[j.1].1.length| * (Cφ ^ α.abs * K ^ β.abs)) *
            (bracket X ^ α.abs * (bracket X)⁻¹ ^ L[j.1].1.length)) ^ 2 *
            pdXV (α + cnt L[j.1].2) (β + b) g X V ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)) hW0
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoef _ X) 2
      _ = ∑ j : Fin N, f j X V := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [f, c]
          rw [← hexp L[j.1] (List.getElem_mem _) X]
          ring

/-- If `0 < ν`, then `yCoeff ν k α β` is nonnegative. -/
theorem yCoeff_nonneg_ml {ν : ℝ} (hν : 0 < ν) (k : ℕ) (α β : MI) : 0 ≤ yCoeff ν k α β :=
  mul_nonneg (zpow_nonneg hν.le _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- `q` belongs to `miPairs n` if and only if `q.1.abs + q.2.abs` is bounded above by `n`. -/
theorem mem_miPairs_iff_ml {q : MI × MI} {n : ℕ} : q ∈ miPairs n ↔ q.1.abs + q.2.abs ≤ n := by
  constructor
  · intro h; exact (Finset.mem_filter.1 h).2
  · intro h
    have h1 : ∀ i, q.1 i < n + 1 := fun i => Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ => Nat.zero_le (q.1 j)) (Finset.mem_univ i)).trans
        (by unfold MI.abs at h; omega))
    have h2 : ∀ i, q.2 i < n + 1 := fun i => Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ => Nat.zero_le (q.2 j)) (Finset.mem_univ i)).trans
        (by unfold MI.abs at h; omega))
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(fun i => ⟨q.1 i, h1 i⟩,
      fun i => ⟨q.2 i, h2 i⟩), Finset.mem_univ _, rfl⟩, h⟩

/-- `α.fact` is bounded above by `α.abs.factorial`. -/
theorem MI.fact_le_factorial_abs (α : MI) : α.fact ≤ α.abs.factorial := by
  unfold MI.fact MI.abs
  rw [Fin.prod_univ_three, Fin.sum_univ_three]
  refine Nat.le_of_dvd (Nat.factorial_pos _) ?_
  exact (Nat.mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add _ _) _).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- `ν^{|p|−k}|α|!/α! ≤ k! ν^{|q|−k}|α'|!/α'!` for `|q| ≤ |p| ≤ k`, `ν ≤ 1`. -/
theorem yCoeff_le_of_le {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k : ℕ} {p q : MI × MI}
    (hp : p ∈ miPairs k) (hq : q.1.abs + q.2.abs ≤ p.1.abs + p.2.abs) :
    yCoeff ν k p.1 p.2 ≤ k.factorial * yCoeff ν k q.1 q.2 := by
  have hpk := mem_miPairs_iff_ml.1 hp
  unfold yCoeff
  have hz : ν ^ ((p.1.abs + p.2.abs : ℤ) - k) ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - k) :=
    zpow_le_zpow_right_of_le_one₀ hν hν1 (by omega)
  have hz0 : 0 ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - k) := zpow_nonneg hν.le _
  have hf1 : ((p.1.abs.factorial : ℝ) / p.1.fact) ≤ k.factorial := by
    have h1 : (1 : ℝ) ≤ p.1.fact := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
        unfold MI.fact; exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
    rw [div_le_iff₀ (by linarith)]
    have : (p.1.abs.factorial : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) k.factorial]
  have hf2 : (1 : ℝ) ≤ (q.1.abs.factorial : ℝ) / q.1.fact := by
    have hpos : (0 : ℝ) < q.1.fact := by
      exact_mod_cast Nat.pos_of_ne_zero (by
        unfold MI.fact; exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
    rw [le_div_iff₀ hpos, one_mul]
    exact_mod_cast MI.fact_le_factorial_abs q.1
  have hf0 : 0 ≤ ((p.1.abs.factorial : ℝ) / p.1.fact) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc ν ^ ((p.1.abs + p.2.abs : ℤ) - k) * ((p.1.abs.factorial : ℝ) / p.1.fact)
      ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - k) * k.factorial := mul_le_mul hz hf1 hf0 hz0
    _ ≤ ν ^ ((q.1.abs + q.2.abs : ℤ) - k) * k.factorial *
          ((q.1.abs.factorial : ℝ) / q.1.fact) := by
        nlinarith [mul_nonneg hz0 (Nat.cast_nonneg (α := ℝ) k.factorial)]
    _ = _ := by ring

/-- **Summation over `(α, β)`** (the Hölder step closing Corollaries 6.7, 6.9 and (6.8c)):
if the `p`-th term is bounded by lower-order norms, `|I_p| ≤ A (Σ_{q∈T p} n_q)^{1−θ}
(Σ_{q∈T p} l_q)^θ`, and `c_p ≤ K c_q` on `T p ⊆ S`, then
`Σ_p c_p|I_p| ≤ #S A K (Σ c n)^{1−θ} (Σ c l)^θ`. -/
theorem sum_terms_le {ι : Type*} (S : Finset ι) (T : ι → Finset ι) (c n l I : ι → ℝ) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hc : ∀ p, 0 ≤ c p)
    (hn : ∀ p, 0 ≤ n p) (hl : ∀ p, 0 ≤ l p) (hT : ∀ p ∈ S, T p ⊆ S)
    (hdom : ∀ p ∈ S, ∀ q ∈ T p, c p ≤ K * c q)
    (hI : ∀ p ∈ S, |I p| ≤ A * (∑ q ∈ T p, n q) ^ (1 - θ) * (∑ q ∈ T p, l q) ^ θ) :
    ∑ p ∈ S, c p * |I p| ≤
      S.card * A * K * (∑ q ∈ S, c q * n q) ^ (1 - θ) * (∑ q ∈ S, c q * l q) ^ θ := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hSn : 0 ≤ ∑ q ∈ S, c q * n q := Finset.sum_nonneg fun q _ => mul_nonneg (hc q) (hn q)
  have hSl : 0 ≤ ∑ q ∈ S, c q * l q := Finset.sum_nonneg fun q _ => mul_nonneg (hc q) (hl q)
  have hdomS : ∀ p ∈ S, ∀ f : ι → ℝ, (∀ q, 0 ≤ f q) →
      c p * ∑ q ∈ T p, f q ≤ K * ∑ q ∈ S, c q * f q := by
    intro p hp f hf
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ q ∈ T p, c p * f q ≤ ∑ q ∈ T p, K * (c q * f q) :=
          Finset.sum_le_sum fun q hq => by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hdom p hp q hq) (hf q)
      _ ≤ ∑ q ∈ S, K * (c q * f q) :=
          Finset.sum_le_sum_of_subset_of_nonneg (hT p hp)
            fun q _ _ => mul_nonneg hK (mul_nonneg (hc q) (hf q))
  have hterm : ∀ p ∈ S, c p * |I p| ≤
      A * K * (∑ q ∈ S, c q * n q) ^ (1 - θ) * (∑ q ∈ S, c q * l q) ^ θ := by
    intro p hp
    have hcp : c p = c p ^ (1 - θ) * c p ^ θ := by
      rw [← Real.rpow_add' (hc p) (by norm_num), sub_add_cancel, Real.rpow_one]
    have hn0 : 0 ≤ ∑ q ∈ T p, n q := Finset.sum_nonneg fun q _ => hn q
    have hl0 : 0 ≤ ∑ q ∈ T p, l q := Finset.sum_nonneg fun q _ => hl q
    have hKK : K ^ (1 - θ) * K ^ θ = K := by
      rw [← Real.rpow_add' hK (by norm_num), sub_add_cancel, Real.rpow_one]
    calc c p * |I p| ≤ c p * (A * (∑ q ∈ T p, n q) ^ (1 - θ) * (∑ q ∈ T p, l q) ^ θ) :=
          mul_le_mul_of_nonneg_left (hI p hp) (hc p)
      _ = A * ((c p * ∑ q ∈ T p, n q) ^ (1 - θ) * (c p * ∑ q ∈ T p, l q) ^ θ) := by
          rw [Real.mul_rpow (hc p) hn0, Real.mul_rpow (hc p) hl0]
          conv_lhs => rw [hcp]
          ring
      _ ≤ A * ((K * ∑ q ∈ S, c q * n q) ^ (1 - θ) * (K * ∑ q ∈ S, c q * l q) ^ θ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            (Real.rpow_le_rpow (mul_nonneg (hc p) hn0) (hdomS p hp n hn) h1θ)
            (Real.rpow_le_rpow (mul_nonneg (hc p) hl0) (hdomS p hp l hl) h0)
            (Real.rpow_nonneg (mul_nonneg (hc p) hl0) _)
            (Real.rpow_nonneg (mul_nonneg hK hSn) _)) hA
      _ = A * K * (∑ q ∈ S, c q * n q) ^ (1 - θ) * (∑ q ∈ S, c q * l q) ^ θ := by
          rw [Real.mul_rpow hK hSn, Real.mul_rpow hK hSl]
          linear_combination (A * (∑ q ∈ S, c q * n q) ^ (1 - θ) * (∑ q ∈ S, c q * l q) ^ θ) *
            hKK
  calc ∑ p ∈ S, c p * |I p| ≤ ∑ _p ∈ S,
        A * K * (∑ q ∈ S, c q * n q) ^ (1 - θ) * (∑ q ∈ S, c q * l q) ^ θ :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- `‖g‖²_{Y^k_η} = Σ c_p ‖D_p g‖²_{Y_η}` and `‖g‖²_{Y^k_{Λ,η}} = Σ c_p ‖D_p g‖²_{Y_{Λ,η}}` as real
numbers, for phase-regular `g`. -/
theorem YkNorm_sq_eq {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) {s : ℝ} (hs : 0 ≤ s)
    {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    B.YkNorm Wt s ν k η g ^ 2 = ∑ p ∈ miPairs k,
        yCoeff ν k p.1 p.2 * (YNormSq η (B.Dab Wt s p.1 p.2 g)).toReal ∧
      B.YkLamNorm Q Wt s ν k η g ^ 2 = ∑ p ∈ miPairs k,
        yCoeff ν k p.1 p.2 * (B.YLamNormSq Q s η (B.Dab Wt s p.1 p.2 g)).toReal := by
  constructor
  · rw [YkNorm, Real.sq_sqrt ENNReal.toReal_nonneg, YkNormSq, ENNReal.toReal_sum fun p _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (YNormSq_lt_top_ml (B.isPhaseRegular_Dab Wt hg hs p.1 p.2)).ne]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (yCoeff_nonneg_ml hν k p.1 p.2)]
  · rw [YkLamNorm, Real.sq_sqrt ENNReal.toReal_nonneg, YkLamNormSq, ENNReal.toReal_sum fun p _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (B.YLamNormSq_lt_top_ml Q (B.isPhaseRegular_Dab Wt hg hs p.1 p.2) hs).ne]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (yCoeff_nonneg_ml hν k p.1 p.2)]

/-- **Corollary 6.9 from per-`(α, β)` bounds**: if every term of `⟨f, g⟩_{Y^k_η}` is bounded by
`A ‖D^{≤|α|+|β|}g‖^{2(1−θ)}_{Y_η} ‖D^{≤|α|+|β|}g‖^{2θ}_{Y_{Λ,η}}`, then
`|⟨f, g⟩_{Y^k_η}| ≲ ‖g‖^{2(1−θ)}_{Y^k_η} ‖g‖^{2θ}_{Y^k_{Λ,η}}`. -/
theorem abs_YkInner_le_of_terms {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) {s : ℝ}
    (hs : 0 ≤ s) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (k : ℕ) (f : PhaseFn) {θ A : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hA : 0 ≤ A)
    (hI : ∀ p ∈ miPairs k, |∫ X, bracket X ^ η * ∫ V, B.Dab Wt s p.1 p.2 f X V *
      B.Dab Wt s p.1 p.2 g X V| ≤
      A * (∑ q ∈ miPairs (p.1.abs + p.2.abs), (YNormSq η (B.Dab Wt s q.1 q.2 g)).toReal) ^ (1 - θ) *
        (∑ q ∈ miPairs (p.1.abs + p.2.abs),
          (B.YLamNormSq Q s η (B.Dab Wt s q.1 q.2 g)).toReal) ^ θ) :
    |B.YkInner Wt s ν k η f g| ≤ (miPairs k).card * A * k.factorial *
      B.YkNorm Wt s ν k η g ^ (2 * (1 - θ)) * B.YkLamNorm Q Wt s ν k η g ^ (2 * θ) := by
  obtain ⟨hN, hL⟩ := B.YkNorm_sq_eq Q Wt hg hs hν k
  have hN0 := B.YkNorm_nonneg_ml Wt s ν k η g
  have hL0 := B.YkLamNorm_nonneg_ml Q Wt s ν k η g
  have key := sum_terms_le (miPairs k) (fun p => miPairs (p.1.abs + p.2.abs))
    (fun p => yCoeff ν k p.1 p.2) (fun q => (YNormSq η (B.Dab Wt s q.1 q.2 g)).toReal)
    (fun q => (B.YLamNormSq Q s η (B.Dab Wt s q.1 q.2 g)).toReal)
    (fun p => ∫ X, bracket X ^ η * ∫ V, B.Dab Wt s p.1 p.2 f X V * B.Dab Wt s p.1 p.2 g X V)
    h0 h1 hA (Nat.cast_nonneg k.factorial) (fun p => yCoeff_nonneg_ml hν k p.1 p.2)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun p hp q hq => mem_miPairs_iff_ml.2
      ((mem_miPairs_iff_ml.1 hq).trans (mem_miPairs_iff_ml.1 hp)))
    (fun p hp q hq => yCoeff_le_of_le hν hν1 hp (mem_miPairs_iff_ml.1 hq)) hI
  rw [← hN, ← hL, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0,
    ← Real.rpow_mul hL0] at key
  push_cast at key
  unfold YkInner
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) key)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [abs_mul, abs_of_nonneg (yCoeff_nonneg_ml hν k p.1 p.2)]

end Background

end KineticTheory.Implosion

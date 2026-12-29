import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Weights.CutoffErrors

/-!
# Weights: the weight `φ₁` (BCGJVY Lemma 4.1)

Part of `LinearStability/Weights/Main.lean`. `Phi1Weight` ((4.1a), (4.1b), (4.2a)), its
consequences (4.4a), and the construction `exists_phi1Weight`.
-/

open PDEResLib (bracket bracket_pos one_le_bracket)
open Real Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open Symb
variable (P : ImplodingProfile)

/-! ### Lemma 4.1: the weight `φ₁` -/

/-- The radial profile `φ₁(ξ) = φ_b(ξ)^{c₂}(1 + c₃⟨ξ⟩)` of (4.1a). -/
def phi1Rad (φb : ℝ → ℝ) (c2 c3 : ℝ) (ξ : ℝ) : ℝ := φb ξ ^ c2 * (1 + c3 * √(1 + ξ ^ 2))

/-- **Lemma 4.1** (data). A radial weight `φ₁ = φ_b^{c₂} φ_f`, `φ_f = 1 + c₃⟨y⟩` (4.1a), with
`φ_b ∈ C^∞` satisfying (4.1b), and the **top-order coercivity condition (4.2a)**

  `(c̄_x ξ + Ū)∂_ξφ₁/φ₁ + i C̄_s|∂_ξφ₁|/φ₁ − (c̄_x + ∂_ξŪ − i|∂_ξC̄_s|) ≤ −μ₁/⟨ξ⟩`

for `ξ > 0`, `i ∈ {0, 1}`, uniformly in `s ≥ 0` and `R₀ ≥ R₀₁`. -/
structure Phi1Weight (χ : R3 → ℝ) where
  /-- The profile `φ_b`. -/
  φb : ℝ → ℝ
  /-- The constant `c₁` in the bound `∂_ξφ_b ≤ −c₁` on `[R₁, R₂]`. -/
  c1 : ℝ
  /-- The exponent `c₂` of `φ_b` in (4.1a). -/
  c2 : ℝ
  /-- The coefficient `c₃` of `⟨ξ⟩` in (4.1a). -/
  c3 : ℝ
  /-- The radius `R₁`, beyond the sonic point, from which `φ_b` decreases at rate at least `c₁`. -/
  R1 : ℝ
  /-- The radius `R₂`; `φ_b = ½` beyond `R₂ + 1`. -/
  R2 : ℝ
  /-- The constant `μ₁` in the coercivity bound (4.2a). -/
  μ1 : ℝ
  /-- The threshold `R₀₁` on `R₀` above which (4.2a) holds. -/
  R01 : ℝ
  /-- `c₁` is positive. -/
  c1_pos : 0 < c1
  /-- `c₂` is positive. -/
  c2_pos : 0 < c2
  /-- `c₃` is positive. -/
  c3_pos : 0 < c3
  /-- `μ₁` is positive. -/
  μ1_pos : 0 < μ1
  /-- `R₁` lies beyond the sonic point. -/
  sonic_lt_R1 : sonicPt P < R1
  /-- `R₁ < R₂`. -/
  R1_lt_R2 : R1 < R2
  /-- The profile `φ_b` is smooth. -/
  contDiff_φb : ContDiff ℝ ∞ φb
  /-- `y ↦ φ_b(|y|)` is smooth on `ℝ³`. -/
  contDiff_field : ContDiff ℝ ∞ (fun X : R3 ↦ φb ‖X‖)
  /-- The profile `φ_b` is positive. -/
  φb_pos : ∀ ξ, 0 < φb ξ
  /-- (4.1b): `φ_b = 1` for `|y| ≤ ξ*`. -/
  φb_eq_one : ∀ ξ, |ξ| ≤ sonicPt P → φb ξ = 1
  /-- (4.1b): `φ_b = ½` for `|y| ≥ R₂ + 1`. -/
  φb_eq_half : ∀ ξ, R2 + 1 ≤ |ξ| → φb ξ = 1 / 2
  /-- (4.1b): `∂_ξφ_b ≤ 0`. -/
  deriv_nonpos : ∀ ξ, 0 ≤ ξ → deriv φb ξ ≤ 0
  /-- (4.1b): `∂_ξφ_b ≤ −c₁` on `[R₁, R₂]`. -/
  deriv_le : ∀ ξ ∈ Icc R1 R2, deriv φb ξ ≤ -c1
  /-- **(4.2a)**. -/
  coercive : ∀ R0 s : ℝ, R01 ≤ R0 → 0 ≤ s → ∀ ξ : ℝ, 0 < ξ → ∀ i ∈ ({0, 1} : Set ℝ),
    (P.cx * ξ + P.U ξ) * deriv (phi1Rad φb c2 c3) ξ / phi1Rad φb c2 c3 ξ +
        i * CsRad P χ R0 s ξ * |deriv (phi1Rad φb c2 c3) ξ| / phi1Rad φb c2 c3 ξ -
        (P.cx + deriv P.U ξ - i * |deriv (CsRad P χ R0 s) ξ|) ≤
      -μ1 / √(1 + ξ ^ 2)

namespace Phi1Weight

variable {P} {χ : R3 → ℝ} (w : Phi1Weight P χ)

/-- The weight `φ₁(X) = φ_b(|X|)^{c₂}(1 + c₃⟨X⟩)` on `ℝ³` (4.1a). -/
def field (X : R3) : ℝ := phi1Rad w.φb w.c2 w.c3 ‖X‖

/-- `w.field X` is positive. -/
theorem field_pos (X : R3) : 0 < w.field X := by
  unfold field phi1Rad
  have := w.φb_pos ‖X‖
  have := w.c3_pos
  positivity

/-- `w.field` is smooth. -/
theorem contDiff_field' : ContDiff ℝ ∞ w.field := by
  have h1 : ContDiff ℝ ∞ (fun X : R3 ↦ w.φb ‖X‖ ^ w.c2) :=
    w.contDiff_field.rpow_const_of_ne fun X ↦ (w.φb_pos ‖X‖).ne'
  have h2 : ContDiff ℝ ∞ (fun X : R3 ↦ √(1 + ‖X‖ ^ 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun X ↦ by positivity
  exact h1.mul (contDiff_const.add (contDiff_const.mul h2))

/-- **(4.4a)**: `φ₁ ≍ ⟨X⟩`. -/
theorem comparable :
    ∃ c K : ℝ, 0 < c ∧ ∀ X : R3, c * bracket X ≤ w.field X ∧ w.field X ≤ K * bracket X := by
  have hs := sonicPt_pos P
  have hR2 : 0 < w.R2 + 1 := by linarith [w.sonic_lt_R1, w.R1_lt_R2]
  have hd : Differentiable ℝ w.φb := w.contDiff_φb.differentiable (by simp)
  have hanti : AntitoneOn w.φb (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn
      hd.differentiableOn fun ξ hξ ↦ w.deriv_nonpos ξ (interior_subset hξ)
  have h0 : w.φb 0 = 1 := w.φb_eq_one 0 (by simpa using hs.le)
  have hbnd : ∀ ξ, 0 ≤ ξ → 1 / 2 ≤ w.φb ξ ∧ w.φb ξ ≤ 1 := fun ξ hξ ↦ by
    refine ⟨?_, h0 ▸ hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hξ) hξ⟩
    rcases le_total ξ (w.R2 + 1) with h | h
    · rw [← w.φb_eq_half (w.R2 + 1) (by rw [abs_of_pos hR2])]
      exact hanti (mem_Ici.2 hξ) (mem_Ici.2 hR2.le) h
    · exact (w.φb_eq_half ξ (by rw [abs_of_nonneg hξ]; exact h)).ge
  refine ⟨(1 / 2) ^ w.c2 * w.c3, 1 + w.c3, mul_pos (by positivity) w.c3_pos, fun X ↦ ?_⟩
  obtain ⟨hb1, hb2⟩ := hbnd ‖X‖ (norm_nonneg X)
  have hj1 : 1 ≤ bracket X := by
    unfold bracket; rw [Real.one_le_sqrt]; nlinarith [norm_nonneg X]
  have hp1 : (1 / 2) ^ w.c2 ≤ w.φb ‖X‖ ^ w.c2 :=
    Real.rpow_le_rpow (by norm_num) hb1 w.c2_pos.le
  have hp2 : w.φb ‖X‖ ^ w.c2 ≤ 1 :=
    Real.rpow_le_one (by linarith) hb2 w.c2_pos.le
  have hf : w.field X = w.φb ‖X‖ ^ w.c2 * (1 + w.c3 * bracket X) := rfl
  have hc3 := w.c3_pos
  have hpp : 0 < (1 / 2 : ℝ) ^ w.c2 := by positivity
  rw [hf]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hp1 (by positivity : (0 : ℝ) ≤ 1 + w.c3 * bracket X)]
  · nlinarith [mul_le_mul_of_nonneg_right hp2 (by positivity : (0 : ℝ) ≤ 1 + w.c3 * bracket X)]

/-- There exists `K : ℕ → ℝ` such that `(∀ i, 0 ≤ K i)` and for every `X`, `w.field` satisfies the
pointwise symbol bounds at `X` with amplitude the velocity bracket of `X` and constants `K`. -/
theorem symb_field :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ X, SymbAt w.field K (bracket X) X := by
  have ha : ContDiff ℝ ∞ (fun X : R3 ↦ w.φb ‖X‖ ^ w.c2) :=
    w.contDiff_field.rpow_const_of_ne fun X ↦ (w.φb_pos ‖X‖).ne'
  obtain ⟨Ka, hKa0, hKa⟩ := exists_symb_of_eq_const ha (ρ0 := w.R2 + 1)
    (a := (1 / 2) ^ w.c2) fun X hX ↦ by
      rw [w.φb_eq_half ‖X‖ (by rwa [abs_of_nonneg (norm_nonneg X)])]
  obtain ⟨Kj, hKj0, hKj⟩ := exists_symb_bracket
  have hc3 := w.c3_pos
  have hj : ContDiff ℝ ∞ (bracket : R3 → ℝ) := by
    have : (bracket : R3 → ℝ) = fun X : R3 ↦ √(1 + ‖X‖ ^ 2) := rfl
    rw [this]
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun X ↦ by positivity
  -- `1 + c₃⟨X⟩`
  set Kf : ℕ → ℝ := fun i ↦ 1 + w.c3 * Kj i
  have hKf0 : ∀ i, 0 ≤ Kf i := fun i ↦ by have := hKj0 i; positivity
  have hf : ∀ X, SymbAt (fun y ↦ 1 + w.c3 * bracket y) Kf (bracket X) X := fun X i ↦ by
    have hρ := rho_nonneg X i
    have hJ := one_le_bracket X
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have := hKj X 0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (bracket_pos X)] at this
      simp only [pow_zero, mul_one] at this ⊢
      nlinarith
    · have hs : ContDiff ℝ ∞ fun y ↦ w.c3 • bracket y := hj.const_smul _
      have e : iteratedFDeriv ℝ (i + 1) (fun y ↦ 1 + w.c3 * bracket y) X =
          iteratedFDeriv ℝ (i + 1) (fun y ↦ w.c3 • bracket y) X := by
        change iteratedFDeriv ℝ (i + 1) (fun y ↦ (1 : ℝ) + w.c3 • bracket y) X = _
        rw [fun_iteratedFDeriv_add_apply contDiff_const.contDiffAt
          (hs.contDiffAt.of_le (by exact_mod_cast le_top)),
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, zero_add]
      rw [e]
      have := (SymbAt.const_smul hj (hKj X) w.c3) (i + 1)
      rw [abs_of_pos hc3] at this
      have h1 : 0 ≤ bracket X * (bracket X)⁻¹ ^ (i + 1) := mul_nonneg (bracket_pos X).le hρ
      have h2 : Kj (i + 1) * (w.c3 * bracket X) * (bracket X)⁻¹ ^ (i + 1) +
          bracket X * (bracket X)⁻¹ ^ (i + 1) = Kf (i + 1) * bracket X * (bracket X)⁻¹ ^ (i + 1) :=
              by
        simp only [Kf]; ring
      linarith
  refine ⟨leib Ka Kf, fun n ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hKa0 i)) (hKf0 _), fun X ↦ ?_⟩
  have := SymbAt.mul ha (contDiff_const.add (contDiff_const.mul hj)) (hKa X) (hf X)
  rw [one_mul] at this
  exact this

/-- **(4.4a)**: `|D^α_X φ₁| ≲_α φ₁` with `D^α_X = φ₁^{|α|}∂^α` (2.24); equivalently
`|∇ʲφ₁| ≲ⱼ φ₁^{1−j}` (in particular `|∇φ₁| ≲ 1`). -/
theorem iteratedFDeriv_le (j : ℕ) :
    ∃ K : ℝ, ∀ X : R3, w.field X ^ j * ‖iteratedFDeriv ℝ j w.field X‖ ≤ K * w.field X := by
  obtain ⟨K, hK0, hK⟩ := w.symb_field
  obtain ⟨c, Kc, hc, hcomp⟩ := w.comparable
  refine ⟨Kc ^ j * K j / c, fun X ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hcomp X
  have hJ := bracket_pos X
  have hφ := w.field_pos X
  have hKc : 0 ≤ Kc := by
    by_contra h; push Not at h; nlinarith
  calc w.field X ^ j * ‖iteratedFDeriv ℝ j w.field X‖
      ≤ (Kc * bracket X) ^ j * (K j * bracket X * (bracket X)⁻¹ ^ j) :=
        mul_le_mul (pow_le_pow_left₀ hφ.le h2 j) (hK X j) (norm_nonneg _) (by positivity)
    _ = Kc ^ j * K j * bracket X := by
        rw [mul_pow, inv_pow]; field_simp
    _ ≤ Kc ^ j * K j / c * w.field X := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Kc ^ j * K j by
          have := hK0 j; positivity)
        nlinarith

end Phi1Weight

/-! #### Construction of `φ₁` -/

/-- The smooth transition has slope `> ½` on some interval `[x₀ − δ, x₀ + δ] ⊂ (0, ∞)`. -/
theorem exists_transition_slope : ∃ x0 δ : ℝ, 0 < δ ∧ δ < x0 ∧
    ∀ x, |x - x0| ≤ δ → 1 / 2 < deriv Real.smoothTransition x := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  obtain ⟨x0, hx0, hD⟩ := exists_deriv_eq_slope Real.smoothTransition zero_lt_one
    Real.smoothTransition.continuous.continuousOn hd.differentiableOn
  rw [Real.smoothTransition.one, Real.smoothTransition.zero] at hD
  norm_num at hD
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hc.continuousAt (1 / 2) one_half_pos
  refine ⟨x0, min (ε / 2) (x0 / 2), lt_min (by positivity) (by linarith [hx0.1]),
    (min_le_right _ _).trans_lt (by linarith [hx0.1]), fun x hx ↦ ?_⟩
  have h1 : dist x x0 < ε := by
    rw [Real.dist_eq]; exact hx.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have := hball h1
  rw [Real.dist_eq, hD, abs_lt] at this
  linarith [this.1]

/-- If `x < 0`, then the derivative of `Real.smoothTransition` at `x` vanishes. -/
theorem deriv_smoothTransition_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[nhds x] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

/-- The derivative of `fun t ↦ 1 - Real.smoothTransition (t ^ 2 - a) / 2` at `ξ` is `-(ξ * deriv
Real.smoothTransition (ξ ^ 2 - a))`. -/
theorem hasDerivAt_transition_sq (a ξ : ℝ) :
    HasDerivAt (fun t ↦ 1 - Real.smoothTransition (t ^ 2 - a) / 2)
      (-(ξ * deriv Real.smoothTransition (ξ ^ 2 - a))) ξ := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - a) (2 * ξ) ξ := by
    simpa using (hasDerivAt_pow 2 ξ).sub_const a
  have h2 := ((hd (ξ ^ 2 - a)).hasDerivAt.comp ξ h1).div_const 2
  have h3 := h2.const_sub 1
  exact h3.congr_deriv (by ring)

/-- The radial derivative of a field along `ξ ↦ ξ e₀`. -/
theorem hasDerivAt_radAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R3 → F}
    {ξ : ℝ} (hf : DifferentiableAt ℝ f (ξ • eR)) :
    HasDerivAt (radAt f) (fderiv ℝ f (ξ • eR) eR) ξ := by
  have h : HasDerivAt (fun t : ℝ ↦ t • eR) eR ξ := by
    simpa using (hasDerivAt_id ξ).smul_const eR
  exact hf.hasFDerivAt.comp_hasDerivAt ξ h

/-- The norm of `eR` equals one. -/
theorem norm_eR : ‖eR‖ = 1 := by simp [eR]

/-- If `f` is differentiable at `ξ • eR`, then the absolute value of `deriv (radAt f) ξ` is
bounded above by the norm of `fderiv ℝ f (ξ • eR)`. -/
theorem abs_deriv_radAt_le {f : R3 → ℝ} {ξ : ℝ} (hf : DifferentiableAt ℝ f (ξ • eR)) :
    |deriv (radAt f) ξ| ≤ ‖fderiv ℝ f (ξ • eR)‖ := by
  rw [(hasDerivAt_radAt hf).deriv, ← Real.norm_eq_abs]
  exact ((fderiv ℝ f (ξ • eR)).le_opNorm eR).trans (by rw [norm_eR, mul_one])

/-- If `0 < ξ`, then the absolute value of `deriv P.U ξ` is bounded above by the norm of `fderiv ℝ
(velField P.U) (ξ • eR)`. -/
theorem abs_deriv_U_le {ξ : ℝ} (hξ : 0 < ξ) :
    |deriv P.U ξ| ≤ ‖fderiv ℝ (velField P.U) (ξ • eR)‖ := by
  have hdv : DifferentiableAt ℝ (velField P.U) (ξ • eR) :=
    P.contDiff_vel.differentiable (by simp) _
  have h1 := hasDerivAt_radAt hdv
  have heq : radAt (velField P.U) =ᶠ[nhds ξ] fun t ↦ P.U t • eR := by
    filter_upwards [Ioi_mem_nhds hξ] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [radAt, velField, norm_smul, norm_eR, Real.norm_eq_abs, abs_of_pos ht', mul_one,
      smul_smul]
    congr 1
    field_simp
  have h2 : HasDerivAt (fun t ↦ P.U t • eR) (deriv P.U ξ • eR) ξ :=
    (hasDerivAt_U P ξ).smul_const eR
  have h3 := (h1.congr_of_eventuallyEq heq.symm).unique h2
  calc |deriv P.U ξ| = ‖deriv P.U ξ • eR‖ := by rw [norm_smul, norm_eR, mul_one,
        Real.norm_eq_abs]
    _ = ‖fderiv ℝ (velField P.U) (ξ • eR) eR‖ := by rw [h3]
    _ ≤ ‖fderiv ℝ (velField P.U) (ξ • eR)‖ :=
        ((fderiv ℝ _ _).le_opNorm eR).trans (by rw [norm_eR, mul_one])

/-- The algebraic core of (4.2a). -/
theorem coercive_alg {A B p p' q J g0 : ℝ} (hp : 0 < p) (hq : 0 < q) (hJ : 0 < J)
    (hB : 0 ≤ B) (hp' : p' ≤ 0) (hg0 : 0 ≤ g0) (hsign : p' * (A - B) ≤ 0) :
    A * (p' * q + p * (g0 / J)) / (p * q) + B * |p' * q + p * (g0 / J)| / (p * q) ≤
      (A + B) * (g0 / (J * q)) := by
  have e1 : (p' * q + p * (g0 / J)) / (p * q) = p' / p + g0 / (J * q) := by
    field_simp
  have e2 : |p' * q + p * (g0 / J)| / (p * q) = |p' / p + g0 / (J * q)| := by
    rw [← e1, abs_div, abs_of_pos (mul_pos hp hq)]
  rw [mul_div_assoc, mul_div_assoc, e1, e2]
  have hg : 0 ≤ g0 / (J * q) := by positivity
  have hpp : p' / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp' hp.le
  have habs : |p' / p + g0 / (J * q)| ≤ -(p' / p) + g0 / (J * q) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonpos hpp, abs_of_nonneg hg]
  have hs : p' / p * (A - B) ≤ 0 := by
    rw [div_mul_eq_mul_div]; exact div_nonpos_of_nonpos_of_nonneg hsign hp.le
  nlinarith [mul_le_mul_of_nonneg_left habs hB]

/-- `C̄_s = C̄` near `ξ e₀` for `0 ≤ ξ < R₀`, hence `|∂_ξC̄_s| ≤ |∂_ξC̄|` there. -/
theorem abs_deriv_CsRad_le_of_lt {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 s ξ : ℝ}
    (hs0 : 0 ≤ s) (hξ0 : 0 ≤ ξ) (hξ : ξ < R0) :
    |deriv (CsRad P χ R0 s) ξ| ≤ |deriv P.C ξ| := by
  have hR0' : 0 < R0 := by linarith
  have hRs : ξ < Rs R0 P.cx s := by
    have : R0 ≤ Rs R0 P.cx s := le_mul_of_one_le_right hR0'.le
      (Real.one_le_exp (mul_nonneg (cx_pos P).le hs0))
    linarith
  have hx := P.modSound_eventuallyEq (fun Y hY ↦ hχ.eq_one Y hY.le) hR0' (s := s)
    (X := ξ • eR) (by simpa [norm_smul, abs_of_nonneg hξ0] using hRs)
  have hc : Continuous fun t : ℝ ↦ t • eR := continuous_id.smul continuous_const
  have hrad : CsRad P χ R0 s =ᶠ[nhds ξ] fun t ↦ P.C |t| := by
    have := hx.comp_tendsto (hc.tendsto ξ)
    filter_upwards [this] with t ht
    simp only [Function.comp] at ht
    rw [CsRad, radAt, ht]
    simp [soundField, norm_smul]
  rw [hrad.deriv_eq]
  exact deriv_C_abs_le P ξ hξ0

/-- If `0 ≤ ξ`, then the velocity bracket of `ξ • eR` equals `√(1 + ξ ^ 2)`. -/
theorem bracket_smul_eR {ξ : ℝ} (hξ : 0 ≤ ξ) : bracket (ξ • eR) = √(1 + ξ ^ 2) := by
  simp [bracket, norm_smul, abs_of_nonneg hξ]

/-- Assume `c0 < D`, `A + B ≤ cx * ξ0 + M`, `0 ≤ A + B`, `0 ≤ g`, `g ≤ c3`, `(cx * ξ0 + M + 1) *
c3 ≤ c0 / 2`, `μ ≤ c0 / 2`, `0 ≤ μ`, and `1 ≤ J`. Then `(A + B) * g - D` is bounded above by `-(μ
/ J)`. -/
theorem coercive_est_near {A B D g c3 cx c0 M ξ0 μ J : ℝ} (hDc : c0 < D)
    (hAB : A + B ≤ cx * ξ0 + M) (hAB0 : 0 ≤ A + B) (hg0 : 0 ≤ g) (hg : g ≤ c3)
    (hc3 : (cx * ξ0 + M + 1) * c3 ≤ c0 / 2) (hμ : μ ≤ c0 / 2) (hμ0 : 0 ≤ μ)
    (hJ1 : 1 ≤ J) : (A + B) * g - D ≤ -(μ / J) := by
  have h1 : (A + B) * g ≤ (cx * ξ0 + M + 1) * c3 :=
    mul_le_mul (by linarith) hg hg0 (by linarith)
  have h2 : μ / J ≤ μ := div_le_self hμ0 hJ1
  linarith

/-- In the far field the coefficient combination is bounded above by the negative coercivity
margin divided by `J`. -/
theorem coercive_est_far {A B D g ξ q J cx K1 E M μ : ℝ} (hDl : cx - K1 * E ≤ D)
    (hKE : K1 * E ≤ cx / 8 / J) (hAB : A + B ≤ cx * ξ + M) (hg0 : 0 ≤ g)
    (hxg : ξ * g ≤ (q - 1) / q) (hMg : M * g ≤ cx / 4 / q) (hqJ : q ≤ 2 * J) (hq0 : 0 < q)
    (hJ0 : 0 < J) (hcx : 0 < cx) (hμ : μ ≤ cx / 4) : (A + B) * g - D ≤ -(μ / J) := by
  have h1 : (A + B) * g ≤ cx * (ξ * g) + M * g := by
    have := mul_le_mul_of_nonneg_right hAB hg0; linarith
  have h2 : cx / (2 * J) ≤ cx / q := div_le_div_of_nonneg_left hcx.le hq0 hqJ
  have e1 : cx * ((q - 1) / q) = cx - cx / q := by field_simp
  have h3 : cx * (ξ * g) ≤ cx * ((q - 1) / q) := mul_le_mul_of_nonneg_left hxg hcx.le
  have h4 : μ / J ≤ cx / 4 / J := div_le_div_of_nonneg_right hμ hJ0.le
  have e2 : cx / (2 * J) = 2 * (cx / 4 / J) := by field_simp; ring
  have e3 : cx / 4 / q = (cx / q) / 4 := by ring
  have e4 : cx / 8 / J = (cx / 4 / J) / 2 := by ring
  linarith

/-- Assume `0 ≤ K1`, `0 ≤ E`, `0 < J`, `0 < cx`, `8 * K1 / cx + 1 ≤ Q`, and `E * Q * J = 1`. Then
`K1 * E` is bounded above by `cx / 8 / J`. -/
theorem kE_le {K1 E J cx Q : ℝ} (hK : 0 ≤ K1) (hE : 0 ≤ E) (hJ : 0 < J) (hcx : 0 < cx)
    (hQ : 8 * K1 / cx + 1 ≤ Q) (hEQ : E * Q * J = 1) : K1 * E ≤ cx / 8 / J := by
  rw [le_div_iff₀ hJ]
  have h1 : 8 * K1 + cx ≤ cx * Q := by
    have := mul_le_mul_of_nonneg_left hQ hcx.le
    rwa [mul_add, mul_div_assoc', mul_comm cx, mul_div_assoc, div_self hcx.ne', mul_one,
      mul_one] at this
  have h2 : K1 * E * J * Q = K1 := by linear_combination K1 * hEQ
  have hQ0 : 0 < Q := by have : 0 ≤ 8 * K1 / cx := by positivity
                         linarith
  have h3 : 0 ≤ K1 * E * J := by positivity
  nlinarith

/-- Assume `0 < c3`, `0 ≤ ξ`, `ξ ≤ J`, and `0 < J`. Then `ξ * (c3 * ξ / (J * (1 + c3 * J)))` is
bounded above by `(1 + c3 * J - 1) / (1 + c3 * J)`. -/
theorem xg_le {c3 ξ J : ℝ} (hc3 : 0 < c3) (hξ : 0 ≤ ξ) (hξJ : ξ ≤ J) (hJ : 0 < J) :
    ξ * (c3 * ξ / (J * (1 + c3 * J))) ≤ (1 + c3 * J - 1) / (1 + c3 * J) := by
  have hq : 0 < 1 + c3 * J := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hq]
  have h1 : ξ * ξ ≤ J * J := mul_le_mul hξJ hξJ hξ hJ.le
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc3.le hq.le)
  nlinarith

/-- The barrier inequality with constant `min (c0 / 2) (P.cx / 4)` (step in the proof of
`exists_coercive`). -/
private theorem exists_coercive_main {P : ImplodingProfile} {χ : R3 → ℝ} (hχ : IsRadialCutoff χ)
    {c0 : ℝ} (hrep : ∀ (ξ : ℝ), 0 ≤ ξ → c0 < 1 / P.r + deriv P.U ξ - |deriv P.C ξ|) {Kv Kv1 : ℝ}
    (hKv1 : ∀ (X : R3), ‖iteratedFDeriv ℝ 1 (velField P.U) X‖ ≤ Kv1 * bracket X ^ (-P.r + 1 - (↑1 :
    ℝ))) {KC Kc1 : ℝ}
    (hKc1 : ∀ (R0 s : ℝ), 1 ≤ R0 → 0 ≤ s → ∀ (X : R3), ‖iteratedFDeriv ℝ 1 (modSound P χ R0 s) X‖ ≤
    Kc1 * bracket X ^ (-P.r + 1 - (↑1 : ℝ))) (hcx : 0 < P.cx) (hcxr : P.cx = 1 / P.r)
    (hr1 : 0 ≤ P.r - 1) {M : ℝ} (hM : M = |Kv| + 2 * |KC|) (hM0 : 0 ≤ M) {K1 : ℝ}
    (hK1 : K1 = |Kv1| + |Kc1|) (hK10 : 0 ≤ K1) {ξ0 : ℝ} (hξ01 : 1 ≤ ξ0)
    (hξ0r : ξ0 ^ (P.r - 1) = 8 * K1 / P.cx + 1) {c3 : ℝ} (hc3pos : 0 < c3) (hc3a : c3 ≤ 1)
    (hc3b : (P.cx * ξ0 + M + 1) * c3 ≤ c0 / 2) (hc3c : M * c3 ≤ P.cx / 4) {R0 s : ℝ} (hs0 : 0 ≤ s)
    {ξ : ℝ} (hξ : 0 < ξ) (hR01 : 1 ≤ R0) (hR0ξ : ξ0 + 1 ≤ R0) {J : ℝ} (hJ1 : 1 ≤ J) (hJ0 : 0 < J)
    (hξJ : ξ ≤ J) {q : ℝ} (hq : q = 1 + c3 * J) (hq0 : 0 < q) {A : ℝ} (hA : A = P.cx * ξ + P.U ξ)
    {B D : ℝ} (hD : D = P.cx + deriv P.U ξ - |deriv (CsRad P χ R0 s) ξ|) (hBpos : 0 < B)
    (hA0 : 0 ≤ A) (hjJ : bracket (ξ • eR) = J) (hUb : |P.U ξ| ≤ |Kv|) (hBb : B ≤ 2 * |KC|) {g : ℝ}
    (hg : g = c3 * ξ / (J * q)) (hg0 : 0 ≤ g) (hgq : g ≤ c3 / q) (hgc : c3 / q ≤ c3)
    (hμ0 : 0 ≤ min (c0 / 2) (P.cx / 4)) : (A + B) * g - D ≤ -(min (c0 / 2) (P.cx / 4) / J) := by
  by_cases hξ0' : ξ < ξ0
  · have hDc : c0 < D := by
      have h1 := hrep ξ hξ.le
      have h2 := abs_deriv_CsRad_le_of_lt P hχ (R0 := R0) hs0 hξ.le (by linarith)
      rw [hD, hcxr]; linarith
    have hAB : A + B ≤ P.cx * ξ0 + M := by
      have := le_abs_self (P.U ξ)
      have : P.cx * ξ ≤ P.cx * ξ0 := mul_le_mul_of_nonneg_left hξ0'.le hcx.le
      rw [hA, hM]; linarith
    exact coercive_est_near hDc hAB (by linarith) hg0 (hgq.trans hgc) hc3b
      (min_le_left _ _) hμ0 hJ1
  · push Not at hξ0'
    have hdC : DifferentiableAt ℝ (modSound P χ R0 s) (ξ • eR) :=
      (contDiff_modSound P hχ R0 s).differentiable (by simp) _
    have hE0 : 0 ≤ J ^ (-P.r) := (Real.rpow_pos_of_pos hJ0 _).le
    have hU1 : |deriv P.U ξ| ≤ |Kv1| * J ^ (-P.r) := by
      refine (abs_deriv_U_le P hξ).trans ?_
      have h := hKv1 (ξ • eR)
      rw [norm_iteratedFDeriv_one, hjJ] at h
      norm_num at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE0)
    have hC1 : |deriv (CsRad P χ R0 s) ξ| ≤ |Kc1| * J ^ (-P.r) := by
      refine (abs_deriv_radAt_le hdC).trans ?_
      have h := hKc1 R0 s hR01 hs0 (ξ • eR)
      rw [norm_iteratedFDeriv_one, hjJ] at h
      norm_num at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE0)
    have hDl : P.cx - K1 * J ^ (-P.r) ≤ D := by
      have := neg_abs_le (deriv P.U ξ)
      rw [hD, hK1, add_mul]; linarith
    have hJr : 8 * K1 / P.cx + 1 ≤ J ^ (P.r - 1) := by
      rw [← hξ0r]
      exact Real.rpow_le_rpow (by linarith) (hξ0'.trans hξJ) hr1
    have hJr0 : 0 < J ^ (P.r - 1) := Real.rpow_pos_of_pos hJ0 _
    have hEJ : J ^ (-P.r) * J ^ (P.r - 1) * J = 1 := by
      rw [← Real.rpow_add hJ0, show -P.r + (P.r - 1) = -1 by ring, Real.rpow_neg_one,
        inv_mul_cancel₀ hJ0.ne']
    have hKE : K1 * J ^ (-P.r) ≤ P.cx / 8 / J := kE_le hK10 hE0 hJ0 hcx hJr hEJ
    have hxg : ξ * g ≤ (q - 1) / q := by
      rw [hg, hq]; exact xg_le hc3pos hξ.le hξJ hJ0
    have hMg : M * g ≤ P.cx / 4 / q := by
      calc M * g ≤ M * (c3 / q) := mul_le_mul_of_nonneg_left hgq hM0
        _ = M * c3 / q := by ring
        _ ≤ P.cx / 4 / q := div_le_div_of_nonneg_right hc3c hq0.le
    have hAB : A + B ≤ P.cx * ξ + M := by
      have := le_abs_self (P.U ξ); rw [hA, hM]; linarith
    have hqJ : q ≤ 2 * J := by
      rw [hq]; have := mul_le_mul_of_nonneg_right hc3a hJ0.le; linarith
    exact coercive_est_far hDl hKE hAB hg0 hxg hMg hqJ hq0 hJ0 hcx (min_le_right _ _)

/-- The constants of Lemma 4.1 and the coercivity (4.2a) for `φ_b = 1 − T(ξ² − a)/2`, `c₂ = 1`. -/
theorem exists_coercive {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) (a : ℝ)
    (ha : a = (sonicPt P + 1) ^ 2) :
    ∃ c3 μ1 R01 : ℝ, 0 < c3 ∧ 0 < μ1 ∧ ∀ R0 s : ℝ, R01 ≤ R0 → 0 ≤ s → ∀ ξ : ℝ, 0 < ξ →
      ∀ i ∈ ({0, 1} : Set ℝ),
      (P.cx * ξ + P.U ξ) * deriv (phi1Rad (fun t ↦ 1 - Real.smoothTransition (t ^ 2 - a) / 2)
          1 c3) ξ / phi1Rad (fun t ↦ 1 - Real.smoothTransition (t ^ 2 - a) / 2) 1 c3 ξ +
        i * CsRad P χ R0 s ξ * |deriv (phi1Rad
          (fun t ↦ 1 - Real.smoothTransition (t ^ 2 - a) / 2) 1 c3) ξ| /
          phi1Rad (fun t ↦ 1 - Real.smoothTransition (t ^ 2 - a) / 2) 1 c3 ξ -
        (P.cx + deriv P.U ξ - i * |deriv (CsRad P χ R0 s) ξ|) ≤ -μ1 / √(1 + ξ ^ 2) := by
  obtain ⟨c0, hc0, hrep⟩ := P.repulsive
  obtain ⟨Kv, hKv⟩ := P.vel_decay 0
  obtain ⟨Kv1, hKv1⟩ := P.vel_decay 1
  obtain ⟨c, KC, hc, hcomp⟩ := modSound_comparable P hχ
  obtain ⟨Kc1, hKc1⟩ := modSound_iteratedFDeriv_le P hχ 1 le_rfl
  obtain ⟨Ro, hRo⟩ := modSound_outgoing P hχ
  have hcx := cx_pos P
  have hr := P.one_lt_r
  have hcxr : P.cx = 1 / P.r := rfl
  have hr1 : 0 < P.r - 1 := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = |Kv| + 2 * |KC| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = |Kv1| + |Kc1| := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have h8 : 0 ≤ 8 * K1 / P.cx := by positivity
  obtain ⟨ξ0, hξ0⟩ : ∃ ξ0, ξ0 = (8 * K1 / P.cx + 1) ^ (1 / (P.r - 1)) := ⟨_, rfl⟩
  have hξ01 : 1 ≤ ξ0 := by rw [hξ0]; exact Real.one_le_rpow (by linarith) (by positivity)
  have hξ0r : ξ0 ^ (P.r - 1) = 8 * K1 / P.cx + 1 := by
    rw [hξ0, ← Real.rpow_mul (by linarith),
      show 1 / (P.r - 1) * (P.r - 1) = 1 by field_simp, Real.rpow_one]
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = min 1 (min (c0 / (2 * (P.cx * ξ0 + M + 1)))
      (P.cx / (4 * (M + 1)))) := ⟨_, rfl⟩
  have hc3pos : 0 < c3 := by rw [hc3]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hc3a : c3 ≤ 1 := by rw [hc3]; exact min_le_left _ _
  have hc3b : (P.cx * ξ0 + M + 1) * c3 ≤ c0 / 2 := by
    have : c3 ≤ c0 / (2 * (P.cx * ξ0 + M + 1)) := by
      rw [hc3]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hc3c : M * c3 ≤ P.cx / 4 := by
    have : c3 ≤ P.cx / (4 * (M + 1)) := by
      rw [hc3]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨c3, min (c0 / 2) (P.cx / 4), max (max Ro 1) (ξ0 + 1), hc3pos,
    lt_min (by positivity) (by positivity), ?_⟩
  intro R0 s hR0 hs0 ξ hξ i hi
  have hR0o : Ro ≤ R0 := (le_max_left _ _).trans ((le_max_left _ _).trans hR0)
  have hR01 : 1 ≤ R0 := (le_max_right _ _).trans ((le_max_left _ _).trans hR0)
  have hR0ξ : ξ0 + 1 ≤ R0 := (le_max_right _ _).trans hR0
  have hR0p : 0 < R0 := by linarith
  obtain ⟨φb, hφb⟩ : ∃ φb : ℝ → ℝ, φb = fun t ↦ 1 - Real.smoothTransition (t ^ 2 - a) / 2 :=
    ⟨_, rfl⟩
  rw [← hφb]
  have hφd : ∀ ξ, HasDerivAt φb (-(ξ * deriv Real.smoothTransition (ξ ^ 2 - a))) ξ := by
    rw [hφb]; exact hasDerivAt_transition_sq a
  have hTd0 : ∀ x, 0 ≤ deriv Real.smoothTransition x := fun x ↦
    Real.smoothTransition.monotone.deriv_nonneg
  have hφpos : 0 < φb ξ := by
    rw [hφb]; linarith [Real.smoothTransition.le_one (ξ ^ 2 - a)]
  obtain ⟨J, hJdef⟩ : ∃ J, J = √(1 + ξ ^ 2) := ⟨_, rfl⟩
  rw [← hJdef]
  have hJ1 : 1 ≤ J := by rw [hJdef, Real.one_le_sqrt]; exact le_add_of_nonneg_right (sq_nonneg ξ)
  have hJ0 : 0 < J := by linarith
  have hξJ : ξ ≤ J := by rw [hJdef]; exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + c3 * J := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; have := mul_pos hc3pos hJ0; linarith
  have hq0 : 0 < q := by linarith
  have hphi : phi1Rad φb 1 c3 = fun t ↦ φb t * (1 + c3 * √(1 + t ^ 2)) := by
    funext t; simp [phi1Rad, Real.rpow_one]
  have hJd : HasDerivAt (fun t ↦ √(1 + t ^ 2)) (ξ / J) ξ := by
    have := ((hasDerivAt_pow 2 ξ).const_add 1).sqrt (by positivity)
    refine this.congr_deriv ?_
    rw [← hJdef]; field_simp; push_cast; ring
  obtain ⟨p', hp'⟩ : ∃ p', p' = -(ξ * deriv Real.smoothTransition (ξ ^ 2 - a)) := ⟨_, rfl⟩
  have hΦd : HasDerivAt (phi1Rad φb 1 c3) (p' * q + φb ξ * (c3 * ξ / J)) ξ := by
    rw [hphi]
    refine ((hφd ξ).mul ((hJd.const_mul c3).const_add 1)).congr_deriv ?_
    rw [← hJdef, hp', hq]; ring
  have hΦ : phi1Rad φb 1 c3 ξ = φb ξ * q := by rw [hphi, hq, hJdef]
  rw [hΦd.deriv, hΦ]
  have hp'0 : p' ≤ 0 := by
    have := mul_nonneg hξ.le (hTd0 (ξ ^ 2 - a)); rw [hp']; linarith
  -- the profile quantities
  obtain ⟨A, hA⟩ : ∃ A, A = P.cx * ξ + P.U ξ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = CsRad P χ R0 s ξ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = P.cx + deriv P.U ξ - |deriv (CsRad P χ R0 s) ξ| := ⟨_, rfl⟩
  have hBpos : 0 < B := by
    rw [hB]; exact P.modSound_pos (fun Y ↦ ⟨hχ.nonneg Y, hχ.le_one Y⟩) hR0p s _
  have hA0 : 0 ≤ A := by
    have := repulsive_integrated P (fun t ht ↦ hcxr ▸ hrep t ht) hξ.le
    have := mul_pos hc0 hξ
    rw [hA]; linarith
  have hRs1 : 1 ≤ Rs R0 P.cx s := one_le_Rs P hR01 hs0
  have hnorm : ‖ξ • eR‖ = ξ := by simp [norm_smul, abs_of_pos hξ]
  have hjJ : bracket (ξ • eR) = J := by rw [hJdef]; exact bracket_smul_eR hξ.le
  have hUb : |P.U ξ| ≤ |Kv| := by
    have h := hKv (ξ • eR)
    rw [norm_iteratedFDeriv_zero] at h
    have hv : ‖velField P.U (ξ • eR)‖ = |P.U ξ| := by
      simp only [velField, hnorm, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hξ]
      field_simp
    rw [hv, hjJ] at h
    simp only [CharP.cast_eq_zero, sub_zero] at h
    have hp : J ^ (-P.r + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by linarith)
    have hp0 : 0 ≤ J ^ (-P.r + 1) := (Real.rpow_pos_of_pos hJ0 _).le
    calc |P.U ξ| ≤ Kv * J ^ (-P.r + 1) := h
      _ ≤ |Kv| * 1 := mul_le_mul (le_abs_self _) hp hp0 (abs_nonneg _)
      _ = |Kv| := mul_one _
  have hBb : B ≤ 2 * |KC| := by
    have h := (hcomp R0 s hR01 hs0 (ξ • eR)).2
    have hp : bracket (ξ • eR) ^ (-P.r + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by rw [hjJ]; exact hJ1) (by linarith)
    have hb : Rs R0 P.cx s ^ (-P.r + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hRs1 (by linarith)
    have hb0 : 0 ≤ Rs R0 P.cx s ^ (-P.r + 1) := (Real.rpow_pos_of_pos (by linarith) _).le
    have hp0 : 0 ≤ bracket (ξ • eR) ^ (-P.r + 1) := (Real.rpow_pos_of_pos (by linarith) _).le
    rw [hB]
    calc CsRad P χ R0 s ξ ≤ KC * (bracket (ξ • eR) ^ (-P.r + 1) + Rs R0 P.cx s ^ (-P.r + 1)) := h
      _ ≤ |KC| * (1 + 1) := mul_le_mul (le_abs_self _) (by linarith) (by positivity)
          (abs_nonneg _)
      _ = 2 * |KC| := by ring
  have hsign : p' * (A - B) ≤ 0 := by
    by_cases hξs : ξ ≤ sonicPt P
    · have hs := sonicPt_pos P
      have : ξ ^ 2 - a < 0 := by
        have h1 : ξ ^ 2 ≤ sonicPt P ^ 2 := pow_le_pow_left₀ hξ.le hξs 2
        have h2 : sonicPt P ^ 2 < (sonicPt P + 1) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) hs.le two_ne_zero
        rw [ha]; linarith
      rw [hp', deriv_smoothTransition_of_neg this]; simp
    · push Not at hξs
      obtain ⟨h1, h2⟩ := hRo R0 s hR0o hs0 ξ hξs
      have : 0 ≤ A - B := by rw [hA, hB]; linarith
      exact mul_nonpos_of_nonpos_of_nonneg hp'0 this
  have core := coercive_alg (A := A) (B := B) hφpos hq0 hJ0 hBpos.le hp'0
    (mul_pos hc3pos hξ).le hsign
  obtain ⟨g, hg⟩ : ∃ g, g = c3 * ξ / (J * q) := ⟨_, rfl⟩
  rw [← hg] at core
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hgq : g ≤ c3 / q := by
    rw [hg, div_le_div_iff₀ (by positivity) hq0]
    have := mul_le_mul_of_nonneg_left hξJ (mul_nonneg hc3pos.le hq0.le)
    linarith
  have hgc : c3 / q ≤ c3 := div_le_self hc3pos.le hq1
  have hμ0 : 0 ≤ min (c0 / 2) (P.cx / 4) := le_min (by positivity) (by positivity)
  have main : (A + B) * g - D ≤ -(min (c0 / 2) (P.cx / 4) / J) := exists_coercive_main hχ hrep hKv1
      hKc1 hcx hcxr hr1.le hM hM0 hK1 hK10 hξ01 hξ0r hc3pos hc3a hc3b hc3c hs0 hξ hR01
      hR0ξ hJ1 hJ0 hξJ
      hq hq0 hA hD hBpos hA0 hjJ hUb hBb hg hg0 hgq hgc hμ0
  have hE : A * (p' * q + φb ξ * (c3 * ξ / J)) / (φb ξ * q) +
      B * |p' * q + φb ξ * (c3 * ξ / J)| / (φb ξ * q) - D ≤
        -(min (c0 / 2) (P.cx / 4) / J) := by linarith
  have hnn : 0 ≤ B * |p' * q + φb ξ * (c3 * ξ / J)| / (φb ξ * q) := by positivity
  rw [← hA, ← hB, neg_div]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl
  · have := abs_nonneg (deriv (CsRad P χ R0 s) ξ)
    simp only [zero_mul, zero_div, add_zero, sub_zero]
    rw [hD] at hE
    linarith
  · simp only [one_mul]
    rw [← hD]
    linarith

/-- **Lemma 4.1** (BCGJVY, after [22, Lemma 3.2], [23, Lemma 3.1]; proof omitted in the paper):
a weight with the properties (4.1), (4.2a) exists. -/
theorem exists_phi1Weight {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) : Nonempty (Phi1Weight P χ) := by
  obtain ⟨x0, δ, hδ, hδx, hT⟩ := exists_transition_slope
  have hs := sonicPt_pos P
  obtain ⟨a, ha⟩ : ∃ a, a = (sonicPt P + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c3, μ1, R01, hc3pos, hμ1, hcoer⟩ := exists_coercive P hχ a ha
  have hsa : √a = sonicPt P + 1 := by rw [ha]; exact Real.sqrt_sq (by linarith)
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hφd : ∀ ξ, HasDerivAt (fun t ↦ 1 - Real.smoothTransition (t ^ 2 - a) / 2)
      (-(ξ * deriv Real.smoothTransition (ξ ^ 2 - a))) ξ := hasDerivAt_transition_sq a
  have hTd0 : ∀ x, 0 ≤ deriv Real.smoothTransition x := fun x ↦
    Real.smoothTransition.monotone.deriv_nonneg
  have hcontT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  have hR1a : sonicPt P + 1 ≤ √(a + x0 - δ) := by
    rw [← hsa]; exact Real.sqrt_le_sqrt (by linarith)
  exact ⟨{
    φb := fun t ↦ 1 - Real.smoothTransition (t ^ 2 - a) / 2
    c1 := 1 / 2
    c2 := 1
    c3 := c3
    R1 := √(a + x0 - δ)
    R2 := √(a + x0 + δ)
    μ1 := μ1
    R01 := R01
    c1_pos := one_half_pos
    c2_pos := one_pos
    c3_pos := hc3pos
    μ1_pos := hμ1
    sonic_lt_R1 := by linarith
    R1_lt_R2 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    contDiff_φb := contDiff_const.sub
      ((hcontT.comp ((contDiff_id.pow 2).sub contDiff_const)).div_const 2)
    contDiff_field := by
      show ContDiff ℝ ∞ (fun X : R3 ↦ 1 - Real.smoothTransition (‖X‖ ^ 2 - a) / 2)
      exact contDiff_const.sub
        ((hcontT.comp ((contDiff_norm_sq ℝ).sub contDiff_const)).div_const 2)
    φb_pos := fun ξ ↦ by linarith [Real.smoothTransition.le_one (ξ ^ 2 - a)]
    φb_eq_one := fun ξ hξ ↦ by
      have h1 : ξ ^ 2 ≤ sonicPt P ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hξ 2
        rwa [sq_abs] at this
      have : ξ ^ 2 - a ≤ 0 := by rw [ha]; nlinarith
      rw [Real.smoothTransition.zero_of_nonpos this]; norm_num
    φb_eq_half := fun ξ hξ ↦ by
      have hR2 : 0 ≤ √(a + x0 + δ) := Real.sqrt_nonneg _
      have hR2s : √(a + x0 + δ) ^ 2 = a + x0 + δ := Real.sq_sqrt (by linarith)
      have h1 : (√(a + x0 + δ) + 1) ^ 2 ≤ ξ ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) hξ 2
        rwa [sq_abs] at this
      have : 1 ≤ ξ ^ 2 - a := by nlinarith
      rw [Real.smoothTransition.one_of_one_le this]; norm_num
    deriv_nonpos := fun ξ hξ ↦ by
      rw [(hφd ξ).deriv]; have := mul_nonneg hξ (hTd0 (ξ ^ 2 - a)); linarith
    deriv_le := fun ξ hξ ↦ by
      rw [(hφd ξ).deriv]
      have hR1 : 0 ≤ √(a + x0 - δ) := Real.sqrt_nonneg _
      have hR1s : √(a + x0 - δ) ^ 2 = a + x0 - δ := Real.sq_sqrt (by linarith)
      have hR2s : √(a + x0 + δ) ^ 2 = a + x0 + δ := Real.sq_sqrt (by linarith)
      have h1 : √(a + x0 - δ) ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ hR1 hξ.1 2
      have h2 : ξ ^ 2 ≤ √(a + x0 + δ) ^ 2 := pow_le_pow_left₀ (hR1.trans hξ.1) hξ.2 2
      have hT' := hT (ξ ^ 2 - a) (by rw [abs_le]; constructor <;> linarith)
      have hξ1 : 1 ≤ ξ := by linarith [hξ.1]
      have := mul_le_mul hξ1 hT'.le (by norm_num) (by linarith)
      linarith
    coercive := hcoer }⟩

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end

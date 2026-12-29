import PDEResLib.KineticTheory.Implosion.Spaces.ProjMacro

/-!
# Linear estimates for the micro-perturbation: helpers

The interpolation exponent `θ = 3/gain` (`CollisionOperator.theta`); the `k = 0` norms, `⟨X⟩`,
the `Λ`-gain and Hölder interpolation; finiteness and interpolation of the `k = 0` norms; Young's
inequality. The integrals over phase space are in `PhaseSpaceIntegration.lean`. BCGJVY §6
(arXiv 2602.05981).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

open PDEResLib (bracket bracket_le_one_add bracket_pos contDiff_bracket_rpow continuous_bracket
  hasFDerivAt_bracket_rpow measurable_ofReal_bracket norm_le_bracket one_le_bracket)

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

/-- The interpolation exponent `θ = 3/gain` (Landau: `3/(γ+2)`). -/
def CollisionOperator.theta (Q : CollisionOperator) : ℝ := 3 / Q.gain

/-! ### Helpers: the `k = 0` norms, `⟨X⟩`, the `Λ`-gain and Hölder interpolation -/

/-- `miPairs 0` equals `{((0 : MI), (0 : MI))}`. -/
theorem miPairs_zero_ml : miPairs 0 = {((0 : MI), (0 : MI))} := by
  ext ⟨a, b⟩
  simp only [miPairs, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p, hp⟩, -⟩
    obtain ⟨rfl, rfl⟩ := hp
    constructor <;> funext i <;> simp [Fin.val_eq_zero]
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨(0, 0), rfl, rfl⟩, by simp [MI.abs]⟩

/-- `pdXV 0 0 g` equals `g`. -/
theorem pdXV_zero_ml (g : PhaseFn) : pdXV 0 0 g = g := by simp [pdXV]

/-- `|∫ w ∫ F| ≤ ∫⁻ w ∫⁻ |F|` for a nonnegative weight `w`. -/
theorem ofReal_abs_integral_integral_le {w : Vel 3 → ℝ} (hw : ∀ X, 0 ≤ w X)
    (F : Vel 3 → Vel 3 → ℝ) :
    ENNReal.ofReal |∫ X, w X * ∫ V, F X V| ≤
      ∫⁻ X, ENNReal.ofReal (w X) * ∫⁻ V, ENNReal.ofReal |F X V| := by
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun X ↦ ?_)
  rw [eNorm_mul, Real.eNorm_eq_ofReal (hw X)]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  congr 1; funext V; exact Real.eNorm_eq_ofReal_abs _

/-- **Hölder interpolation** for iterated weighted lower integrals:
`∫ w ∫ a^{1−θ} b^θ ≤ (∫ w ∫ a)^{1−θ} (∫ w ∫ b)^θ`. -/
theorem lintegral_interp {a b : Vel 3 → Vel 3 → ℝ≥0∞} {w : Vel 3 → ℝ≥0∞}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (hw : Measurable w) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∫⁻ X, w X * ∫⁻ V, a X V ^ (1 - θ) * b X V ^ θ ≤
      (∫⁻ X, w X * ∫⁻ V, a X V) ^ (1 - θ) * (∫⁻ X, w X * ∫⁻ V, b X V) ^ θ := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  calc ∫⁻ X, w X * ∫⁻ V, a X V ^ (1 - θ) * b X V ^ θ
      ≤ ∫⁻ X, w X * ((∫⁻ V, a X V) ^ (1 - θ) * (∫⁻ V, b X V) ^ θ) := by
        refine lintegral_mono fun X ↦ ?_
        gcongr
        exact ENNReal.lintegral_mul_norm_pow_le (ha.comp measurable_prodMk_left).aemeasurable
          (hb.comp measurable_prodMk_left).aemeasurable h1θ h0 (by ring)
    _ = ∫⁻ X, (w X * ∫⁻ V, a X V) ^ (1 - θ) * (w X * ∫⁻ V, b X V) ^ θ := by
        refine lintegral_congr fun X ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ h0]
        have hw1 : w X = w X ^ (1 - θ) * w X ^ θ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ h0, sub_add_cancel, ENNReal.rpow_one]
        conv_lhs => rw [hw1]
        ring
    _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le
        (hw.mul ha.lintegral_prod_right').aemeasurable
        (hw.mul hb.lintegral_prod_right').aemeasurable h1θ h0 (by ring)

/-- `ofReal(Λ^θ g²) = ofReal(g²)^{1−θ} ofReal(Λ g²)^θ`. -/
theorem ofReal_interp_split {L x : ℝ} (hL : 0 ≤ L) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ENNReal.ofReal (L ^ θ * x ^ 2) =
      ENNReal.ofReal (x ^ 2) ^ (1 - θ) * ENNReal.ofReal (L * x ^ 2) ^ θ := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h0.le, ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow hL (by positivity)]
  congr 1
  rcases (sq_nonneg x).eq_or_lt with hx | hx
  · rw [← hx, Real.zero_rpow (by linarith), Real.zero_rpow h0.ne']; ring
  · rw [show (x ^ 2) ^ (1 - θ) * (L ^ θ * (x ^ 2) ^ θ) = L ^ θ * ((x ^ 2) ^ θ * (x ^ 2) ^ (1 - θ))
      by ring, ← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-- `yCoeff 1 0 0 0` equals one. -/
theorem yCoeff_zero_ml : yCoeff 1 0 0 0 = 1 := by simp [yCoeff, FMAux.miabs_zero, MI.fact]

/-- `B.YkInner Wt s 1 0 η f g` is the integral `∫ X, bracket X ^ η * ∫ V, f X V * g X V`. -/
theorem YkInner_zero_ml (s η : ℝ) (f g : PhaseFn) :
    B.YkInner Wt s 1 0 η f g = ∫ X, bracket X ^ η * ∫ V, f X V * g X V := by
  simp [YkInner, miPairs_zero_ml, yCoeff_zero_ml, FMAux.Dab_zero]

/-- `B.YkNormSq Wt s 1 0 η g` equals `YNormSq η g`. -/
theorem YkNormSq_zero_ml (s η : ℝ) (g : PhaseFn) : B.YkNormSq Wt s 1 0 η g = YNormSq η g := by
  simp [YkNormSq, miPairs_zero_ml, yCoeff_zero_ml, FMAux.Dab_zero]

/-- `B.YkLamNormSq Q Wt s 1 0 η g` equals `B.YLamNormSq Q s η g`. -/
theorem YkLamNormSq_zero_ml (s η : ℝ) (g : PhaseFn) :
    B.YkLamNormSq Q Wt s 1 0 η g = B.YLamNormSq Q s η g := by
  simp [YkLamNormSq, miPairs_zero_ml, yCoeff_zero_ml, FMAux.Dab_zero]

/-- `B.Cs s` is continuous. -/
theorem continuous_Cs_ml (s : ℝ) : Continuous (B.Cs s) := by
  have h1 := B.P.contDiff_sound.continuous
  have h2 := B.contDiff_χ.continuous
  unfold Cs; fun_prop

/-- `B.Ubar` is continuous. -/
theorem continuous_Ubar_ml : Continuous B.Ubar := B.P.contDiff_vel.continuous

/-- `fun p : Vel 3 × Vel 3 ↦ B.Lam Q s p.1 p.2` is continuous. -/
theorem continuous_Lam_ml (s : ℝ) : Continuous fun p : Vel 3 × Vel 3 ↦ B.Lam Q s p.1 p.2 := by
  have hC := B.continuous_Cs_ml s
  have hU := B.continuous_Ubar_ml
  unfold Lam Vring
  refine Continuous.mul ?_ ?_
  · exact (hC.comp continuous_fst).rpow_const fun p ↦ Or.inl (B.Cs_pos s p.1).ne'
  · refine (continuous_bracket.comp ?_).rpow_const fun p ↦ Or.inl (bracket_pos _).ne'
    exact ((hC.comp continuous_fst).inv₀ fun p ↦ (B.Cs_pos s p.1).ne').smul
      (continuous_snd.sub (hU.comp continuous_fst))

/-- `B.Lam Q s X V` is nonnegative. -/
theorem Lam_nonneg_ml (s : ℝ) (X V : Vel 3) : 0 ≤ B.Lam Q s X V := by
  unfold Lam
  exact mul_nonneg (Real.rpow_nonneg (B.Cs_pos s X).le _) (Real.rpow_nonneg (bracket_pos _).le _)

/-- **The velocity gain in local variables**: `∫ Λ h² dV ≲ ‖h‖²_σ` (from
`CollisionOperator.gain_le_dissNormSq` by the change of variables `V = Ū + C̄_s W`). -/
theorem lintegral_lam_le_sigma : ∃ C : ℝ, 0 < C ∧ ∀ (B : Background) (s : ℝ) (X : Vel 3)
    (h : Vel 3 → ℝ), IsSchwartzFn (fun W ↦ h (B.Ubar X + B.Cs s X • W)) →
    ∫⁻ V, ENNReal.ofReal (B.Lam Q s X V * h V ^ 2) ≤ ENNReal.ofReal C * B.sigmaNormSq Q s X h := by
  obtain ⟨C, hC, hgain⟩ := Q.gain_le_dissNormSq
  refine ⟨C, hC, fun B s X h hh ↦ ?_⟩
  have hc := B.Cs_pos s X
  set c := B.Cs s X
  set U := B.Ubar X
  rw [FMAux.lintegral_affine hc U]
  have hpt : ∀ W, ENNReal.ofReal (B.Lam Q s X (U + c • W) * h (U + c • W) ^ 2) =
      ENNReal.ofReal (c ^ (Q.γ + 3)) * ENNReal.ofReal (bracket W ^ Q.gain * h (U + c • W) ^ 2) := by
    intro W
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Lam, Vring, c, U, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.ne',
      one_smul]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (c ^ 3) * (ENNReal.ofReal (c ^ (Q.γ + 3)) *
        ∫⁻ W, ENNReal.ofReal (bracket W ^ Q.gain * h (U + c • W) ^ 2))
      ≤ ENNReal.ofReal (c ^ 3) * (ENNReal.ofReal (c ^ (Q.γ + 3)) *
        (ENNReal.ofReal C * Q.dissNormSq fun W ↦ h (U + c • W))) := by
        gcongr; exact hgain _ hh
    _ = ENNReal.ofReal C * B.sigmaNormSq Q s X h := by
        have hp : c ^ 3 * c ^ (Q.γ + 3) = c ^ (Q.γ + 6) := by
          rw [show Q.γ + 6 = ((3 : ℕ) : ℝ) + (Q.γ + 3) by push_cast; ring,
            Real.rpow_add hc ((3 : ℕ) : ℝ) (Q.γ + 3), Real.rpow_natCast]
        rw [sigmaNormSq, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hp]
        ring

end Background

/-- `‖L‖² ≤ 3 Σᵢ (L eᵢ)²` for a linear form on `ℝ³`. -/
theorem norm_clm_sq_le (L : Vel 3 →L[ℝ] ℝ) :
    ‖L‖ ^ 2 ≤ 3 * ∑ i : Fin 3, (L (EuclideanSpace.single i 1)) ^ 2 := by
  have hb : ‖L‖ ≤ ∑ i : Fin 3, |L (EuclideanSpace.single i 1)| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    conv_lhs => rw [Background.vec_eq_sum v]
    rw [map_sum, Real.norm_eq_abs, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
    gcongr
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h0 : 0 ≤ ‖L‖ := norm_nonneg _
  simp only [Fin.sum_univ_three] at hb ⊢
  nlinarith [abs_nonneg (L (EuclideanSpace.single 0 1)), abs_nonneg (L (EuclideanSpace.single 1 1)),
    abs_nonneg (L (EuclideanSpace.single 2 1)), sq_abs (L (EuclideanSpace.single 0 1)),
    sq_abs (L (EuclideanSpace.single 1 1)), sq_abs (L (EuclideanSpace.single 2 1)),
    sq_nonneg (|L (EuclideanSpace.single 0 1)| - |L (EuclideanSpace.single 1 1)|),
    sq_nonneg (|L (EuclideanSpace.single 1 1)| - |L (EuclideanSpace.single 2 1)|),
    sq_nonneg (|L (EuclideanSpace.single 0 1)| - |L (EuclideanSpace.single 2 1)|)]

/-- `pdXV 0 (Pi.single i 1) g` equals the velocity partial derivative of `g` in direction `i`. -/
theorem pdXV_single_ml (i : Fin 3) (g : PhaseFn) : pdXV 0 (Pi.single i 1) g = pdV i g := by
  fin_cases i <;> simp [pdXV]

/-! ### Helpers: finiteness and interpolation of the `k = 0` norms -/

/-- If `0 ≤ a`, then `√a ^ (2 * p)` equals `a ^ p`. -/
theorem sqrt_rpow_two_mul {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : √a ^ (2 * p) = a ^ p := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; ring_nf

/-- If `fun p : Vel 3 × Vel 3 ↦ g p.1 p.2` is continuous, then the uncurried form of `fun X V ↦
ENNReal.ofReal (g X V ^ 2)` is measurable. -/
theorem measurable_ofReal_sq {g : PhaseFn} (hg : Continuous fun p : Vel 3 × Vel 3 ↦ g p.1 p.2) :
    Measurable (Function.uncurry fun X V ↦ ENNReal.ofReal (g X V ^ 2)) :=
  ENNReal.measurable_ofReal.comp (hg.pow 2).measurable

/-- `‖g‖²_{Y_η} < ∞` for phase-regular `g`. -/
theorem YNormSq_lt_top_ml {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) : YNormSq η g < ⊤ := by
  have h := hg.2 0 0 0
  simp only [Background.FMAux.miabs_zero, pdXV_zero_ml, CharP.cast_eq_zero, mul_zero, add_zero,
      pow_zero,
    mul_one] at h
  unfold YNormSq
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun X ↦ ?_)) h
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun V ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos X).le _)]

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-- `B.YkNorm Wt s ν k η g` is nonnegative. -/
theorem YkNorm_nonneg_ml (s ν : ℝ) (k : ℕ) (η : ℝ) (g : PhaseFn) : 0 ≤ B.YkNorm Wt s ν k η g :=
  Real.sqrt_nonneg _

/-- `B.YkLamNorm Q Wt s ν k η g` is nonnegative. -/
theorem YkLamNorm_nonneg_ml (s ν : ℝ) (k : ℕ) (η : ℝ) (g : PhaseFn) :
    0 ≤ B.YkLamNorm Q Wt s ν k η g :=
  Real.sqrt_nonneg _

/-- Sections of phase-regular functions in local velocity variables are Schwartz. -/
theorem isSchwartzFn_local_ml {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (s : ℝ) (X : Vel 3) :
    IsSchwartzFn (fun W ↦ g X (B.Ubar X + B.Cs s X • W)) := by
  have h := isSchwartzFn_comp_smul (isSchwartzFn_comp_add (hg.schwartzFn X) (B.Ubar X))
    (B.Cs_pos s X).ne'
  simpa [add_comm] using h

/-- Bound of the `σ`-norm of `g X` by the velocity integral `I X` (step in the proof of
`YLamNormSq_lt_top_ml`). -/
private theorem YLamNormSq_lt_top_ml_hσ {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) {s c C : ℝ}
    (hc : 0 < c) (KU : ℝ) {CH : ℝ} (hCH : 0 < CH)
    (hH : ∀ (g : Vel 3 → ℝ), IsSchwartzFn g → Q.dissNormSq g ≤ ENNReal.ofReal CH * ∫⁻ v : Vel 3,
    ENNReal.ofReal (bracket v ^ Q.gain * (g v ^ 2 + ‖fderiv ℝ g v‖ ^ 2))) (hR1 : 1 ≤ B.Rs s)
    {c₀ : ℝ} (hc₀_def : c₀ = c * B.Rs s ^ (-B.r + 1)) (hc₀ : 0 < c₀) (hlow : ∀ X, c₀ ≤ B.Cs s X)
    (hup : ∀ X, B.Cs s X ≤ 2 * |C|) {m : ℕ} (hm_def : m = ⌈|Q.gain|⌉₊) {K₁ : ℝ}
    (hK₁_def : K₁ = 1 + (1 + |KU|) / c₀)
    (hw : ∀ X (V : Vel 3), bracket (B.Vring s X V) ^ Q.gain ≤ K₁ ^ m * bracket V ^ m) {Kc : ℝ}
    (hKc_def : Kc = c₀ ^ (Q.γ + 3) + (2 * |C|) ^ (Q.γ + 3)) {Kd : ℝ}
    (hKd_def : Kd = 1 + 3 * (2 * |C|) ^ 2) {I : Vel 3 → ℝ≥0∞}
    (hI_def : I = fun X ↦ ∫⁻ V, (ENNReal.ofReal (bracket V ^ m * g X V ^ 2) + ∑ i : Fin 3,
    ENNReal.ofReal (bracket V ^ m * pdV i g X V ^ 2))) :
    ∀ X, B.sigmaNormSq Q s X (g X) ≤ ENNReal.ofReal (CH * Kc * (K₁ ^ m * Kd)) * I X := by
  subst hI_def hKd_def hKc_def hK₁_def hm_def hc₀_def
  set c₀ : ℝ := c * B.Rs s ^ (-B.r + 1) with hc₀_def
  set m : ℕ := ⌈|Q.gain|⌉₊ with hm_def
  set K₁ : ℝ := 1 + (1 + |KU|) / c₀ with hK₁_def
  set Kc : ℝ := c₀ ^ (Q.γ + 3) + (2 * |C|) ^ (Q.γ + 3) with hKc_def
  set Kd : ℝ := 1 + 3 * (2 * |C|) ^ 2 with hKd_def
  set I : Vel 3 → ℝ≥0∞ := fun X ↦ ∫⁻ V, (ENNReal.ofReal (bracket V ^ m * g X V ^ 2) + ∑ i : Fin 3,
      ENNReal.ofReal (bracket V ^ m * pdV i g X V ^ 2)) with hI_def
  intro X
  have hcX := B.Cs_pos s X
  set cX := B.Cs s X with hcXdef
  set U := B.Ubar X with hUdef
  set h : Vel 3 → ℝ := fun W ↦ g X (U + cX • W) with hhdef
  have hh : IsSchwartzFn h := B.isSchwartzFn_local_ml hg s X
  have hgd : Differentiable ℝ (g X) :=
    (hg.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hD : ∀ W, ‖fderiv ℝ h W‖ ≤ cX * ‖fderiv ℝ (g X) (U + cX • W)‖ := by
    intro W
    have haff : HasFDerivAt (fun W : Vel 3 ↦ U + cX • W)
        (cX • ContinuousLinearMap.id ℝ (Vel 3)) W :=
      ((hasFDerivAt_id W).const_smul cX).const_add U
    have hcomp := ((hgd (U + cX • W)).hasFDerivAt.comp W haff).fderiv
    rw [show h = (g X) ∘ (fun W ↦ U + cX • W) from rfl, hcomp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    gcongr
    refine ContinuousLinearMap.opNorm_le_bound _ hcX.le fun v ↦ ?_
    simp [norm_smul, abs_of_pos hcX]
  set F : Vel 3 → ℝ≥0∞ := fun V ↦ ENNReal.ofReal (bracket (cX⁻¹ • (V - U)) ^ Q.gain *
    (g X V ^ 2 + cX ^ 2 * ‖fderiv ℝ (g X) V‖ ^ 2)) with hFdef
  have hFW : ∀ W : Vel 3, ENNReal.ofReal (bracket W ^ Q.gain * (h W ^ 2 + ‖fderiv ℝ h W‖ ^ 2)) ≤
      F (U + cX • W) := by
    intro W
    simp only [hFdef, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hcX.ne', one_smul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hj := Real.rpow_nonneg (bracket_pos W).le Q.gain
    have hd : ‖fderiv ℝ h W‖ ^ 2 ≤ cX ^ 2 * ‖fderiv ℝ (g X) (U + cX • W)‖ ^ 2 := by
      rw [← mul_pow]; gcongr; exact hD W
    exact mul_le_mul_of_nonneg_left (by simp only [hhdef]; linarith) hj
  have hc3 : ENNReal.ofReal (cX ^ 3) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hcv : ∫⁻ W, F (U + cX • W) = (ENNReal.ofReal (cX ^ 3))⁻¹ * ∫⁻ V, F V := by
    rw [FMAux.lintegral_affine hcX U F, ← mul_assoc, ENNReal.inv_mul_cancel hc3
      ENNReal.ofReal_ne_top, one_mul]
  have hF : ∀ V : Vel 3, F V ≤ ENNReal.ofReal (K₁ ^ m * Kd) * (ENNReal.ofReal (bracket V ^ m *
      g X V ^ 2) +
      ∑ i : Fin 3, ENNReal.ofReal (bracket V ^ m * pdV i g X V ^ 2)) := by
    intro V
    have hjV := pow_nonneg (bracket_pos V).le m
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : bracket (cX⁻¹ • (V - U)) ^ Q.gain ≤ K₁ ^ m * bracket V ^ m := hw X V
    have hn := norm_clm_sq_le (fderiv ℝ (g X) V)
    have hc2 : cX ^ 2 ≤ (2 * |C|) ^ 2 := by have := hup X; gcongr
    have hpd : ∀ i, pdV i g X V = fderiv ℝ (g X) V (EuclideanSpace.single i 1) := fun i ↦ rfl
    simp only [hpd]
    set S := ∑ i : Fin 3, (fderiv ℝ (g X) V (EuclideanSpace.single i 1)) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h2 : g X V ^ 2 + cX ^ 2 * ‖fderiv ℝ (g X) V‖ ^ 2 ≤ Kd * (g X V ^ 2 + S) := by
      have e1 : cX ^ 2 * ‖fderiv ℝ (g X) V‖ ^ 2 ≤ (2 * |C|) ^ 2 * (3 * S) :=
        mul_le_mul hc2 hn (sq_nonneg _) (sq_nonneg _)
      have e2 : 0 ≤ (2 * |C|) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (g X V)]
    calc bracket (cX⁻¹ • (V - U)) ^ Q.gain * (g X V ^ 2 + cX ^ 2 * ‖fderiv ℝ (g X) V‖ ^ 2)
        ≤ (K₁ ^ m * bracket V ^ m) * (Kd * (g X V ^ 2 + S)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = K₁ ^ m * Kd * (bracket V ^ m * g X V ^ 2 + ∑ i : Fin 3,
          bracket V ^ m * fderiv ℝ (g X) V (EuclideanSpace.single i 1) ^ 2) := by
          rw [← Finset.mul_sum]; ring
  have hKc : cX ^ (Q.γ + 3) ≤ Kc := by
    have h0 := Real.rpow_nonneg hc₀.le (Q.γ + 3)
    have h0' := Real.rpow_nonneg (abs_nonneg C |>.trans (by linarith [abs_nonneg C]) :
      (0 : ℝ) ≤ 2 * |C|) (Q.γ + 3)
    rcases le_or_gt 0 (Q.γ + 3) with hp | hp
    · have := Real.rpow_le_rpow hcX.le (hup X) hp; linarith
    · have := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hp.le (Set.mem_Ioi.2 hc₀)
        (Set.mem_Ioi.2 hcX) (hlow X)
      simp only at this; linarith
  have hpow : ENNReal.ofReal (cX ^ (Q.γ + 6)) * (ENNReal.ofReal (cX ^ 3))⁻¹ ≤
      ENNReal.ofReal Kc := by
    have e : cX ^ (Q.γ + 6) = cX ^ 3 * cX ^ (Q.γ + 3) := by
      rw [show Q.γ + 6 = ((3 : ℕ) : ℝ) + (Q.γ + 3) by push_cast; ring,
        Real.rpow_add hcX ((3 : ℕ) : ℝ) (Q.γ + 3), Real.rpow_natCast]
    rw [e, ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (cX ^ 3)), mul_assoc,
      ENNReal.mul_inv_cancel hc3 ENNReal.ofReal_ne_top, mul_one]
    exact ENNReal.ofReal_le_ofReal hKc
  have hIF : ∫⁻ V, F V ≤ ENNReal.ofReal (K₁ ^ m * Kd) * I X := by
    simp only [I]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hF
  calc B.sigmaNormSq Q s X (g X) = ENNReal.ofReal (cX ^ (Q.γ + 6)) * Q.dissNormSq h := rfl
    _ ≤ ENNReal.ofReal (cX ^ (Q.γ + 6)) * (ENNReal.ofReal CH *
          ∫⁻ W, ENNReal.ofReal (bracket W ^ Q.gain * (h W ^ 2 + ‖fderiv ℝ h W‖ ^ 2))) := by
        gcongr; exact hH h hh
    _ ≤ ENNReal.ofReal (cX ^ (Q.γ + 6)) * (ENNReal.ofReal CH * ∫⁻ W, F (U + cX • W)) := by
        gcongr with W; exact hFW W
    _ = ENNReal.ofReal (cX ^ (Q.γ + 6)) * (ENNReal.ofReal CH *
          ((ENNReal.ofReal (cX ^ 3))⁻¹ * ∫⁻ V, F V)) := by rw [hcv]
    _ ≤ ENNReal.ofReal (cX ^ (Q.γ + 6)) * (ENNReal.ofReal CH *
          ((ENNReal.ofReal (cX ^ 3))⁻¹ * (ENNReal.ofReal (K₁ ^ m * Kd) * I X))) := by
        gcongr
    _ = (ENNReal.ofReal (cX ^ (Q.γ + 6)) * (ENNReal.ofReal (cX ^ 3))⁻¹) *
          (ENNReal.ofReal CH * (ENNReal.ofReal (K₁ ^ m * Kd) * I X)) := by ring
    _ ≤ ENNReal.ofReal Kc * (ENNReal.ofReal CH * (ENNReal.ofReal (K₁ ^ m * Kd) * I X)) := by
        gcongr
    _ = ENNReal.ofReal (CH * Kc * (K₁ ^ m * Kd)) * I X := by
        have hKc0 : 0 ≤ Kc := by positivity
        rw [ENNReal.ofReal_mul (mul_nonneg hCH.le hKc0), ENNReal.ofReal_mul hCH.le]; ring

/-- `‖g‖²_{Y_{Λ,η}} < ∞` for phase-regular `g` (the `σ`-norm is dominated by a weighted
`H¹_V`-norm, `CollisionOperator.dissNormSq_le_H1`, and `C̄_s ≍ 1` for fixed `s`). -/
theorem YLamNormSq_lt_top_ml {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) {s : ℝ} (hs : 0 ≤ s) :
    B.YLamNormSq Q s η g < ⊤ := by
  obtain ⟨c, C, hc, hCs⟩ := B.Cs_comparable
  obtain ⟨KU, hKU⟩ := B.P.vel_decay 0
  obtain ⟨CH, hCH, hH⟩ := Q.dissNormSq_le_H1
  have hr1 := B.P.one_lt_r
  have hR1 : 1 ≤ B.Rs s := by
    unfold Rs
    have := B.one_le_R0
    have : 1 ≤ Real.exp (s / B.r) := Real.one_le_exp (div_nonneg hs (by positivity))
    nlinarith
  have hRp : 0 < B.Rs s ^ (-B.r + 1) := Real.rpow_pos_of_pos (B.Rs_pos s) _
  set c₀ := c * B.Rs s ^ (-B.r + 1)
  have hc₀ : 0 < c₀ := mul_pos hc hRp
  have hlow : ∀ X, c₀ ≤ B.Cs s X := fun X ↦ by
    have h : c * (bracket X ^ (-B.r + 1) + B.Rs s ^ (-B.r + 1)) ≤ B.Cs s X :=
      (hCs B.R0 B.one_le_R0 s hs X).1
    have hj := Real.rpow_nonneg (bracket_pos X).le (-B.r + 1)
    exact le_trans (by nlinarith) h
  have hup : ∀ X, B.Cs s X ≤ 2 * |C| := fun X ↦ by
    have h : B.Cs s X ≤ C * (bracket X ^ (-B.r + 1) + B.Rs s ^ (-B.r + 1)) :=
      (hCs B.R0 B.one_le_R0 s hs X).2
    have h1 : bracket X ^ (-B.r + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by linarith)
    have h2 : B.Rs s ^ (-B.r + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
    have hj := Real.rpow_nonneg (bracket_pos X).le (-B.r + 1)
    calc B.Cs s X ≤ C * (bracket X ^ (-B.r + 1) + B.Rs s ^ (-B.r + 1)) := h
      _ ≤ |C| * (bracket X ^ (-B.r + 1) + B.Rs s ^ (-B.r + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C| * 2 := by gcongr; linarith
      _ = 2 * |C| := by ring
  have hU : ∀ X, ‖B.Ubar X‖ ≤ |KU| := fun X ↦ by
    have h := hKU X
    rw [norm_iteratedFDeriv_zero] at h
    have h1 : bracket X ^ (-B.r + 1 - ((0 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by simp; linarith)
    have hj := Real.rpow_nonneg (bracket_pos X).le (-B.r + 1 - ((0 : ℕ) : ℝ))
    calc ‖B.Ubar X‖ = ‖FluidEquations.CompressibleEuler.Implosion.velField B.P.U X‖ := rfl
      _ ≤ KU * bracket X ^ (-B.r + 1 - ((0 : ℕ) : ℝ)) := h
      _ ≤ |KU| * bracket X ^ (-B.r + 1 - ((0 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hj
      _ ≤ |KU| * 1 := by gcongr
      _ = |KU| := mul_one _
  -- the velocity weight
  set m := ⌈|Q.gain|⌉₊
  set K₁ := 1 + (1 + |KU|) / c₀
  have hK₁ : 0 ≤ K₁ := by positivity
  have hw : ∀ X (V : Vel 3), bracket (B.Vring s X V) ^ Q.gain ≤ K₁ ^ m * bracket V ^ m := fun X V ↦
      by
    have hj1 := one_le_bracket (B.Vring s X V)
    have e1 : bracket (B.Vring s X V) ^ Q.gain ≤ bracket (B.Vring s X V) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hj1 ((le_abs_self _).trans (Nat.le_ceil _))
    rw [Real.rpow_natCast] at e1
    refine e1.trans ?_
    rw [← mul_pow]
    gcongr
    have hcs := B.Cs_pos s X
    have hVr : ‖B.Vring s X V‖ ≤ (‖V‖ + |KU|) / c₀ := by
      unfold Vring
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcs), inv_mul_eq_div]
      exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (by gcongr; exact hU X))
        hc₀ (hlow X)
    have hV1 := one_le_bracket V
    have hV2 := norm_le_bracket V
    calc bracket (B.Vring s X V) ≤ 1 + ‖B.Vring s X V‖ := bracket_le_one_add _
      _ ≤ 1 + (‖V‖ + |KU|) / c₀ := by gcongr
      _ ≤ 1 * bracket V + (1 + |KU|) / c₀ * bracket V := by
          rw [div_mul_eq_mul_div]
          gcongr
          · linarith
          · nlinarith [abs_nonneg KU]
      _ = K₁ * bracket V := by ring
  -- measurability
  have hgc : Continuous fun p : Vel 3 × Vel 3 ↦ g p.1 p.2 := hg.1.continuous
  have hpm : ∀ i, Measurable fun p : Vel 3 × Vel 3 ↦ pdV i g p.1 p.2 := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.measurable.comp
      (measurable_fderiv_with_param ℝ (f := g) hgc)
  have hjm : Measurable fun V : Vel 3 ↦ bracket V ^ m := (continuous_bracket.pow m).measurable
  -- the pointwise bound on the σ-norm
  set Kc := c₀ ^ (Q.γ + 3) + (2 * |C|) ^ (Q.γ + 3)
  set Kd := 1 + 3 * (2 * |C|) ^ 2
  set I : Vel 3 → ℝ≥0∞ := fun X ↦ ∫⁻ V, (ENNReal.ofReal (bracket V ^ m * g X V ^ 2) +
    ∑ i : Fin 3, ENNReal.ofReal (bracket V ^ m * pdV i g X V ^ 2))
  have hσ : ∀ X, B.sigmaNormSq Q s X (g X) ≤ ENNReal.ofReal (CH * Kc * (K₁ ^ m * Kd)) * I X :=
      YLamNormSq_lt_top_ml_hσ B Q hg hc KU hCH hH hR1 rfl hc₀ hlow hup rfl rfl hw rfl rfl rfl
  have hwm : Measurable fun X : Vel 3 ↦ bracket X ^ η :=
    (continuous_bracket.rpow_const fun X ↦ Or.inl (bracket_pos X).ne').measurable
  have hAm : Measurable (Function.uncurry fun X V ↦
      ENNReal.ofReal (bracket X ^ η * bracket V ^ m * g X V ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((hwm.comp measurable_fst).mul (hjm.comp measurable_snd)).mul
      (hgc.measurable.pow_const 2))
  have hBm : ∀ i, Measurable (Function.uncurry fun X V ↦
      ENNReal.ofReal (bracket X ^ η * bracket V ^ m * pdV i g X V ^ 2)) := fun i ↦
    ENNReal.measurable_ofReal.comp (((hwm.comp measurable_fst).mul (hjm.comp measurable_snd)).mul
      ((hpm i).pow_const 2))
  have hfin0 : ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ η * bracket V ^ m * g X V ^ 2) < ⊤ := by
    simpa [FMAux.miabs_zero, pdXV_zero_ml] using hg.2 0 0 m
  have hfini : ∀ i, ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ η * bracket V ^ m * pdV i g X V ^ 2) <
      ⊤ :=
    fun i ↦ by
      have h := hg.2 0 (Pi.single i 1) m
      rw [pdXV_single_ml] at h
      simpa [FMAux.miabs_zero] using h
  have hX : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η) * I X =
      (∫⁻ V, ENNReal.ofReal (bracket X ^ η * bracket V ^ m * g X V ^ 2)) +
        ∑ i : Fin 3, ∫⁻ V, ENNReal.ofReal (bracket X ^ η * bracket V ^ m * pdV i g X V ^ 2) := by
    intro X
    have hw0 := Real.rpow_nonneg (bracket_pos X).le η
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpt : ∀ V : Vel 3, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (bracket V ^ m *
        g X V ^ 2) +
        ∑ i : Fin 3, ENNReal.ofReal (bracket V ^ m * pdV i g X V ^ 2)) =
        ENNReal.ofReal (bracket X ^ η * bracket V ^ m * g X V ^ 2) +
          ∑ i : Fin 3, ENNReal.ofReal (bracket X ^ η * bracket V ^ m * pdV i g X V ^ 2) := by
      intro V
      rw [mul_add, Finset.mul_sum, ← ENNReal.ofReal_mul hw0]
      simp_rw [← ENNReal.ofReal_mul hw0, mul_assoc]
    simp_rw [hpt]
    have hA1 : Measurable fun V ↦ ENNReal.ofReal (bracket X ^ η * bracket V ^ m * g X V ^ 2) :=
      hAm.of_uncurry_left
    have hB1 : ∀ i, Measurable fun V ↦
        ENNReal.ofReal (bracket X ^ η * bracket V ^ m * pdV i g X V ^ 2) := fun i ↦
      (hBm i).of_uncurry_left
    rw [lintegral_add_left hA1, lintegral_finsetSum _ fun i _ ↦ hB1 i]
  calc B.YLamNormSq Q s η g
      ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
          (ENNReal.ofReal (CH * Kc * (K₁ ^ m * Kd)) * I X) :=
        lintegral_mono fun X ↦ by gcongr; exact hσ X
    _ = ENNReal.ofReal (CH * Kc * (K₁ ^ m * Kd)) * ((∫⁻ X, ∫⁻ V,
          ENNReal.ofReal (bracket X ^ η * bracket V ^ m * g X V ^ 2)) + ∑ i : Fin 3, ∫⁻ X, ∫⁻ V,
          ENNReal.ofReal (bracket X ^ η * bracket V ^ m * pdV i g X V ^ 2)) := by
        have hA2 : Measurable fun X ↦ ∫⁻ V,
            ENNReal.ofReal (bracket X ^ η * bracket V ^ m * g X V ^ 2) := hAm.lintegral_prod_right
        have hB2 : ∀ i, Measurable fun X ↦ ∫⁻ V,
            ENNReal.ofReal (bracket X ^ η * bracket V ^ m * pdV i g X V ^ 2) := fun i ↦
          (hBm i).lintegral_prod_right
        rw [← lintegral_finsetSum _ fun i _ ↦ hB2 i, ← lintegral_add_left hA2,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun X ↦ ?_
        rw [← hX]; ring
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hfin0,
        ENNReal.sum_lt_top.2 fun i _ ↦ hfini i⟩)

/-- **Interpolation between `Y_η` and `Y_{Λ,η}`**:
`∫⟨X⟩^η ∫ Λ^θ g² ≤ ‖g‖^{2(1−θ)}_{Y_η} (C ‖g‖²_{Y_{Λ,η}})^θ`. -/
theorem lintegral_lam_rpow_le : ∃ C : ℝ, 0 < C ∧ ∀ (B : Background) (s η θ : ℝ), 0 < θ → θ < 1 →
    ∀ g, IsPhaseRegular η g →
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (B.Lam Q s X V ^ θ * g X V ^ 2) ≤
      YNormSq η g ^ (1 - θ) * (ENNReal.ofReal C * B.YLamNormSq Q s η g) ^ θ := by
  obtain ⟨C, hC, hlam⟩ := lintegral_lam_le_sigma Q
  refine ⟨C, hC, fun B s η θ h0 h1 g hg ↦ ?_⟩
  have hgc : Continuous fun p : Vel 3 × Vel 3 ↦ g p.1 p.2 := hg.1.continuous
  simp_rw [ofReal_interp_split (B.Lam_nonneg_ml Q s _ _) h0 h1]
  have hb : Measurable (Function.uncurry fun X V ↦ ENNReal.ofReal (B.Lam Q s X V * g X V ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((B.continuous_Lam_ml Q s).mul (hgc.pow 2)).measurable
  refine (lintegral_interp (measurable_ofReal_sq hgc) hb (measurable_ofReal_bracket η)
    h0.le h1.le).trans ?_
  gcongr
  · exact le_rfl
  · unfold YLamNormSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun X ↦ ?_
    rw [mul_left_comm]
    gcongr
    exact hlam B s X (g X) (B.isSchwartzFn_local_ml hg s X)

/-- The interpolation bound in real form:
`∫⟨X⟩^η ∫ Λ^θ g² ≤ C ‖g‖^{2(1−θ)}_{Y_η} ‖g‖^{2θ}_{Y_{Λ,η}}` (as `ENNReal.ofReal`). -/
theorem lintegral_lam_rpow_le_real : ∃ C : ℝ, 0 < C ∧ ∀ (B : Background) (s η θ : ℝ), 0 ≤ s →
    0 < θ → θ < 1 → ∀ g, IsPhaseRegular η g →
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (B.Lam Q s X V ^ θ * g X V ^ 2) ≤
      ENNReal.ofReal (C ^ θ * B.YkNorm Wt s 1 0 η g ^ (2 * (1 - θ)) *
        B.YkLamNorm Q Wt s 1 0 η g ^ (2 * θ)) := by
  obtain ⟨C, hC, h⟩ := lintegral_lam_rpow_le Q
  refine ⟨C, hC, fun B s η θ hs h0 h1 g hg ↦ (h B s η θ h0 h1 g hg).trans (le_of_eq ?_)⟩
  have hY := (YNormSq_lt_top_ml hg).ne
  have hL := (B.YLamNormSq_lt_top_ml Q hg hs).ne
  rw [YkNorm, YkLamNorm, YkNormSq_zero_ml, YkLamNormSq_zero_ml,
    sqrt_rpow_two_mul ENNReal.toReal_nonneg, sqrt_rpow_two_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_toReal hY, ← ENNReal.ofReal_toReal hL, ← ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h0.le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
    Real.mul_rpow hC.le ENNReal.toReal_nonneg]
  ring_nf

end Background

/-- Snapshots of a regular family are phase-regular. -/
theorem IsRegularFamily.isPhaseRegular {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g)
    (s : ℝ) : IsPhaseRegular η (g s) := by
  refine ⟨hg.1.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)), ?_⟩
  intro α β m
  refine lt_of_le_of_lt (lintegral_mono fun X ↦ lintegral_mono fun V ↦ ?_)
    (hg.2 |s| α β m 0)
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun τ (_ : τ ∈ Icc (-|s|) |s|) ↦
    ENNReal.ofReal (bracket X ^ (η + 2 * α.abs) * bracket V ^ m *
      iteratedDeriv 0 (fun τ ↦ pdXV α β (g τ) X V) τ ^ 2)) s ⟨neg_abs_le s, le_abs_self s⟩)
  simp

/-- The spatial partial derivative of `(0 : PhaseFn)` in direction `i` vanishes. -/
theorem pdX_zero_ml (i : Fin 3) : pdX i (0 : PhaseFn) = 0 := by
  funext X V; simp [pdX]

/-- The velocity partial derivative of `(0 : PhaseFn)` in direction `i` vanishes. -/
theorem pdV_zero_ml (i : Fin 3) : pdV i (0 : PhaseFn) = 0 := by
  funext X V; simp [pdV]

/-- `pdXV α β (0 : PhaseFn)` vanishes. -/
theorem pdXV_zero_fn_ml (α β : MI) : pdXV α β (0 : PhaseFn) = 0 := by
  simp only [pdXV, Function.iterate_fixed (pdX_zero_ml _), Function.iterate_fixed (pdV_zero_ml _)]

/-- **Young's inequality with a small parameter**: for `1/2 ≤ θ < 1`, `0 < ε ≤ 1`,
`C x^{1−θ} y^θ ≤ (a/ε) y + K ε x` with `K` independent of `ε` (uses `θ/(1−θ) ≥ 1`). -/
theorem young_eps {C a θ : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y ε : ℝ, 0 ≤ x → 0 ≤ y → 0 < ε → ε ≤ 1 →
      C * (x ^ (1 - θ) * y ^ θ) ≤ a / ε * y + K * ε * x := by
  set p := θ / (1 - θ) with hp
  have h1θ : 0 < 1 - θ := by linarith
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ h1θ]; linarith
  rcases hC.eq_or_lt with rfl | hC
  · exact ⟨0, le_rfl, fun x y ε hx hy hε _ ↦ by simp only [zero_mul]; positivity⟩
  refine ⟨C * (1 - θ) * (C * θ / a) ^ p, by positivity, fun x y ε hx hy hε hε1 ↦ ?_⟩
  set δ := a / (C * θ * ε) with hδ
  have hδ0 : 0 < δ := by positivity
  have hθ0 : 0 < θ := by linarith
  have hAM := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le
    (mul_nonneg hx (Real.rpow_nonneg hδ0.le (-p))) (mul_nonneg hδ0.le hy) (by ring)
  have hprod : (x * δ ^ (-p)) ^ (1 - θ) * (δ * y) ^ θ = x ^ (1 - θ) * y ^ θ := by
    rw [Real.mul_rpow hx (Real.rpow_nonneg hδ0.le _), Real.mul_rpow hδ0.le hy,
      ← Real.rpow_mul hδ0.le]
    have : δ ^ (-p * (1 - θ)) * δ ^ θ = 1 := by
      rw [← Real.rpow_add hδ0, hp, show -(θ / (1 - θ)) * (1 - θ) + θ = 0 by field_simp; ring,
        Real.rpow_zero]
    calc x ^ (1 - θ) * δ ^ (-p * (1 - θ)) * (δ ^ θ * y ^ θ)
        = x ^ (1 - θ) * y ^ θ * (δ ^ (-p * (1 - θ)) * δ ^ θ) := by ring
      _ = _ := by rw [this, mul_one]
  rw [hprod] at hAM
  have hδp : δ ^ (-p) = (C * θ / a) ^ p * ε ^ p := by
    rw [Real.rpow_neg hδ0.le, hδ, ← Real.inv_rpow (by positivity), inv_div,
      ← Real.mul_rpow (by positivity) hε.le]
    congr 1; field_simp
  have hεp : ε ^ p ≤ ε := by
    calc ε ^ p ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε1 hp1
      _ = ε := Real.rpow_one ε
  calc C * (x ^ (1 - θ) * y ^ θ) ≤ C * ((1 - θ) * (x * δ ^ (-p)) + θ * (δ * y)) := by gcongr
    _ = C * (1 - θ) * (C * θ / a) ^ p * ε ^ p * x + a / ε * y := by
        rw [hδp, hδ]; field_simp
    _ ≤ C * (1 - θ) * (C * θ / a) ^ p * ε * x + a / ε * y := by gcongr
    _ = _ := by ring

/-- `C N L ≤ (a/ε) L² + (C²/(4a)) ε N²`. This is Young's inequality with a small parameter. -/
theorem young_eps_half {C a N L ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    C * N * L ≤ a / ε * L ^ 2 + C ^ 2 / (4 * a) * ε * N ^ 2 := by
  have h4 : 0 < 4 * a * ε := by positivity
  have e : a / ε * L ^ 2 + C ^ 2 / (4 * a) * ε * N ^ 2 - C * N * L =
      (2 * a * L - C * ε * N) ^ 2 / (4 * a * ε) := by
    field_simp; ring
  have := div_nonneg (sq_nonneg (2 * a * L - C * ε * N)) h4.le
  linarith

end KineticTheory.Implosion

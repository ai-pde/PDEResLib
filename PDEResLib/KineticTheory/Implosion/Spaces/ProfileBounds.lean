import PDEResLib.KineticTheory.Implosion.Spaces.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# Profile bounds (auxiliary)

Uniform (over siblings `B'` of `B`) bounds on `⟨X⟩`, `R_s`, `C̄_s`, `Ū`, `φ₁` and their
derivatives (`Background.SpAux`), and the predicate `BDn.BD` for derivative bounds at a point.
(The former rescaled-derivative bounds for `Λ`, the rescalings and `M₁` are now derived from the
symbol calculus, `Calculus/SymbolCalculus.lean`.) BCGJVY Appendix C (arXiv 2602.05981).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos norm_le_bracket one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open FluidEquations.CompressibleEuler.Implosion (soundField velField)

namespace SpAux

/-! Auxiliary bounds on `⟨X⟩`, `R_s`, `C̄_s`, `Ū`, `φ₁` (uniform over siblings). -/


/-- If `0 ≤ s`, then `1` is bounded above by `B.Rs s`. -/
theorem one_le_Rs {s : ℝ} (hs : 0 ≤ s) : 1 ≤ B.Rs s := by
  unfold Rs
  have : 1 ≤ Real.exp (s / B.r) :=
    Real.one_le_exp (div_nonneg hs (by linarith [B.P.one_lt_r]))
  nlinarith [B.one_le_R0]

/-- If `∀ X, c * bracket X ^ (-B.r + 1) ≤ soundField B.P.C X`, then `min c 1 * bracket X ^ (-B.r +
1)` is bounded above by `B.Cs s X`. -/
theorem Cs_lower_of {c : ℝ}
    (h : ∀ X, c * bracket X ^ (-B.r + 1) ≤ soundField B.P.C X) (s : ℝ) (X : Vel 3) :
    min c 1 * bracket X ^ (-B.r + 1) ≤ B.Cs s X := by
  set t := B.χ ((B.Rs s)⁻¹ • X) with ht
  set J := bracket X ^ (-B.r + 1) with hJdef
  have ht0 : 0 ≤ t := B.χ_nonneg _
  have ht1 : t ≤ 1 := B.χ_le_one _
  have hJ : 0 < J := rpow_pos_of_pos (bracket_pos X) _
  have hR : J * (1 - t) ≤ B.Rs s ^ (-B.r + 1) * (1 - t) := by
    rcases ht1.lt_or_eq with hlt | heq
    · apply mul_le_mul_of_nonneg_right _ (by linarith)
      have hX : B.Rs s < ‖X‖ := by
        by_contra hle
        replace hle := not_lt.mp hle
        have h1 : ‖(B.Rs s)⁻¹ • X‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (B.Rs_pos s).le]
          rw [inv_mul_le_iff₀ (B.Rs_pos s)]; linarith
        exact absurd (B.χ_eq_one _ h1) hlt.ne
      exact Real.rpow_le_rpow_of_nonpos (B.Rs_pos s) (hX.le.trans (norm_le_bracket X))
        (by linarith [B.P.one_lt_r])
    · rw [heq]; simp
  have hs := h X
  have h1 : min c 1 ≤ c := min_le_left _ _
  have h2 : min c 1 ≤ 1 := min_le_right _ _
  have e1 : t * (min c 1 * J) ≤ t * (c * J) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hJ.le) ht0
  have e2 : (1 - t) * (min c 1 * J) ≤ J * (1 - t) := by
    rw [mul_comm J]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have e3 : t * (c * J) ≤ soundField B.P.C X * t := by
    rw [mul_comm _ t]; exact mul_le_mul_of_nonneg_left hs ht0
  unfold Cs
  rw [← ht]
  nlinarith

/-- If `∀ X, soundField B.P.C X ≤ K * bracket X ^ (-B.r + 1)` and `0 ≤ s`, then `B.Cs s X` is
bounded above by `max K 1`. -/
theorem Cs_le_of {K : ℝ} (h : ∀ X, soundField B.P.C X ≤ K * bracket X ^ (-B.r + 1)) {s : ℝ}
    (hs : 0 ≤ s) (X : Vel 3) : B.Cs s X ≤ max K 1 := by
  set t := B.χ ((B.Rs s)⁻¹ • X) with ht
  set m := max K 1
  have ht0 : 0 ≤ t := B.χ_nonneg _
  have ht1 : t ≤ 1 := B.χ_le_one _
  have hm1 : 1 ≤ m := le_max_right _ _
  have hmK : K ≤ m := le_max_left _ _
  have hJ1 : bracket X ^ (-B.r + 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by linarith [B.P.one_lt_r])
  have hJ0 : 0 ≤ bracket X ^ (-B.r + 1) := (rpow_pos_of_pos (bracket_pos X) _).le
  have hR1 : B.Rs s ^ (-B.r + 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_Rs B hs) (by linarith [B.P.one_lt_r])
  have hS : soundField B.P.C X ≤ m := by
    calc soundField B.P.C X ≤ K * bracket X ^ (-B.r + 1) := h X
      _ ≤ m * bracket X ^ (-B.r + 1) := mul_le_mul_of_nonneg_right hmK hJ0
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left hJ1 (by linarith)
      _ = m := mul_one m
  unfold Cs
  rw [← ht]
  have e1 : soundField B.P.C X * t ≤ m * t := mul_le_mul_of_nonneg_right hS ht0
  have e2 : B.Rs s ^ (-B.r + 1) * (1 - t) ≤ m * (1 - t) :=
    mul_le_mul_of_nonneg_right (hR1.trans hm1) (by linarith)
  nlinarith

/-- Two-sided bounds on `C̄_s` uniform over siblings. -/
theorem Cs_bounds : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ B', B.Sibling B' → ∀ s X,
    c * bracket X ^ (-B.r + 1) ≤ B'.Cs s X ∧ (0 ≤ s → B'.Cs s X ≤ K) := by
  obtain ⟨c, K, hc, h⟩ := B.P.sound_comparable
  refine ⟨min c 1, max K 1, lt_min hc one_pos, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun B' hB' s X => ?_⟩
  obtain ⟨hP, -⟩ := hB'
  have h' := h
  rw [← hP] at h'
  have hr : B.r = B'.r := by simp [Background.r, hP]
  rw [hr]
  exact ⟨Cs_lower_of B' (fun X => (h' X).1) s X,
    fun hs => Cs_le_of B' (fun X => (h' X).2) hs X⟩

/-- The background velocity is bounded in norm by a constant times the local sound speed,
uniformly over sibling backgrounds and nonnegative times. -/
theorem Ubar_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s X,
    ‖B'.Ubar X‖ ≤ K * B'.Cs s X := by
  obtain ⟨c, K', hc, -, hb⟩ := Cs_bounds B
  obtain ⟨K, hK⟩ := B.P.vel_decay 0
  refine ⟨max K 0 / c, by positivity, fun B' hB' s X => ?_⟩
  have h1 := hK X
  rw [norm_iteratedFDeriv_zero] at h1
  have hU : B'.Ubar X = velField B.P.U X := by
    simp [Ubar, FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.vel, hB'.1]
  rw [hU]
  have hJ0 : 0 ≤ bracket X ^ (-B.r + 1) := (rpow_pos_of_pos (bracket_pos X) _).le
  have h2 := (hb B' hB' s X).1
  simp only [CharP.cast_eq_zero, sub_zero] at h1
  calc ‖velField B.P.U X‖ ≤ K * bracket X ^ (-B.P.r + 1) := h1
    _ ≤ max K 0 * bracket X ^ (-B.r + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) hJ0
    _ ≤ max K 0 * (B'.Cs s X / c) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        rw [le_div_iff₀ hc]; linarith
    _ = max K 0 / c * B'.Cs s X := by ring

/-- `⟨X⟩⁻¹ ≲ C̄_s^a` whenever `(r − 1) a ≤ 1`. -/
theorem bracket_inv_le_Cs_rpow (a : ℝ) (ha : (B.r - 1) * a ≤ 1) : ∃ C : ℝ, ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ X, bracket X ^ (-1 : ℝ) ≤ C * B'.Cs s X ^ a := by
  obtain ⟨c, K, hc, hK, hb⟩ := Cs_bounds B
  rcases le_or_gt 0 a with h0 | h0
  · refine ⟨(c ^ a)⁻¹, fun B' hB' s _ X => ?_⟩
    have hcs := (hb B' hB' s X).1
    have hJ := bracket_pos X
    have hca : 0 < c ^ a := rpow_pos_of_pos hc a
    have e1 : (c * bracket X ^ (-B.r + 1)) ^ a ≤ B'.Cs s X ^ a :=
      Real.rpow_le_rpow (by positivity) hcs h0
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hJ.le] at e1
    have e2 : bracket X ^ (-1 : ℝ) ≤ bracket X ^ ((-B.r + 1) * a) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by nlinarith)
    rw [inv_mul_eq_div, le_div_iff₀ hca]
    nlinarith
  · refine ⟨(K ^ a)⁻¹, fun B' hB' s hs X => ?_⟩
    have hcs := (hb B' hB' s X)
    have hpos : 0 < B'.Cs s X := B'.Cs_pos s X
    have e1 : K ^ a ≤ B'.Cs s X ^ a := Real.rpow_le_rpow_of_nonpos hpos (hcs.2 hs) h0.le
    have hKa : 0 < K ^ a := rpow_pos_of_pos hK a
    have e2 : bracket X ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by norm_num)
    rw [inv_mul_eq_div, le_div_iff₀ hKa]
    nlinarith


/-- `B.Lam Q s X V ^ p` equals `B.Cs s X ^ ((Q.γ + 3) * p) * bracket (B.Vring s X V) ^ (Q.gain *
p)`. -/
theorem Lam_rpow (s : ℝ) (X V : Vel 3) (p : ℝ) :
    B.Lam Q s X V ^ p = B.Cs s X ^ ((Q.γ + 3) * p) * bracket (B.Vring s X V) ^ (Q.gain * p) := by
  have hC := B.Cs_pos s X
  have hj := bracket_pos (B.Vring s X V)
  unfold Lam
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC.le,
    ← Real.rpow_mul hj.le]


/-- `C̄_s` is smooth in `X`. -/
theorem contDiff_Cs (s : ℝ) : ContDiff ℝ ∞ (B.Cs s) := by
  have hχ : ContDiff ℝ ∞ (fun X : Vel 3 => B.χ ((B.Rs s)⁻¹ • X)) :=
    B.contDiff_χ.comp (contDiff_id.const_smul _)
  exact (B.P.contDiff_sound.mul hχ).add (contDiff_const.mul (contDiff_const.sub hχ))

/-- `∇χ` is bounded and vanishes outside `1 ≤ |y| ≤ 2`. -/
theorem fderiv_χ_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Vel 3,
    ‖fderiv ℝ B.χ y‖ ≤ M ∧ (fderiv ℝ B.χ y ≠ 0 → 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 2) := by
  have hc : Continuous (fderiv ℝ B.χ) := B.contDiff_χ.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vel 3) 2).exists_bound_of_continuousOn
    hc.continuousOn
  have hout : ∀ y : Vel 3, 2 < ‖y‖ → fderiv ℝ B.χ y = 0 := by
    intro y hy
    have : B.χ =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_norm).mem_nhds hy] with z hz
      exact B.χ_eq_zero z (le_of_lt hz)
    rw [this.fderiv_eq]; simp
  have hin : ∀ y : Vel 3, ‖y‖ < 1 → fderiv ℝ B.χ y = 0 := by
    intro y hy
    have : B.χ =ᶠ[nhds y] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      exact B.χ_eq_one z (le_of_lt hz)
    rw [this.fderiv_eq]; simp
  refine ⟨max M 0, le_max_right _ _, fun y => ⟨?_, fun h => ⟨?_, ?_⟩⟩⟩
  · by_cases hy : ‖y‖ ≤ 2
    · exact (hM y (by simpa using hy)).trans (le_max_left _ _)
    · rw [hout y (not_le.mp hy)]; simp
  · by_contra h'; exact h (hin y (not_le.mp h'))
  · by_contra h'; exact h (hout y (not_le.mp h'))

/-- `|∇C̄_s| ≲ C̄_s ⟨X⟩⁻¹`, uniformly over siblings and `s ≥ 0`. -/
theorem Cs_fderiv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
    ‖fderiv ℝ (B'.Cs s) X‖ ≤ C * B'.Cs s X * (bracket X)⁻¹ := by
  obtain ⟨c, Kc, hc, hKc, hb⟩ := Cs_bounds B
  obtain ⟨c0, K, hc0, hK⟩ := B.P.sound_comparable
  obtain ⟨K1, hK1⟩ := B.P.sound_decay 1
  obtain ⟨M, hM0, hM⟩ := fderiv_χ_bound B
  set A : ℝ := max K1 0 + (max K 0 + 5 ^ ((B.r - 1) / 2)) * √5 * M with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A / c, by positivity, fun B' hB' s hs X => ?_⟩
  obtain ⟨hP, hχ⟩ := hB'
  have hr : B'.r = B.r := by simp [Background.r, hP]
  set R := B'.Rs s with hRdef
  have hR1 : 1 ≤ R := one_le_Rs B' hs
  have hR0 : 0 < R := by linarith
  set y := R⁻¹ • X with hy
  set sf := soundField B.P.C with hsf
  set cR := R ^ (-B.r + 1) with hcR
  have hcR0 : 0 < cR := rpow_pos_of_pos hR0 _
  set χR : Vel 3 → ℝ := fun Z => B.χ (R⁻¹ • Z) with hχR
  have hJ := bracket_pos X
  have hJ1 := one_le_bracket X
  have hJr : 0 < bracket X ^ (-B.r + 1) := rpow_pos_of_pos hJ _
  -- the formula for `C̄_s`
  have hCs : B'.Cs s = fun Z => sf Z * χR Z + cR * (1 - χR Z) := by
    funext Z; simp only [Cs, hP, hχ, hr, hsf, hχR, hcR, hRdef]
  have hsfd : Differentiable ℝ sf := B.P.contDiff_sound.differentiable (by simp)
  have hχd : Differentiable ℝ B.χ := B.contDiff_χ.differentiable (by simp)
  have hχRd : HasFDerivAt χR ((fderiv ℝ B.χ y).comp (R⁻¹ • ContinuousLinearMap.id ℝ _)) X :=
    (hχd y).hasFDerivAt.comp X ((R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)).hasFDerivAt)
  have hD : HasFDerivAt (B'.Cs s) ((sf X - cR) • (fderiv ℝ B.χ y).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ _) + χR X • fderiv ℝ sf X) X := by
    rw [hCs]
    have := ((hsfd X).hasFDerivAt.mul hχRd).add ((hasFDerivAt_const cR X).mul
      ((hasFDerivAt_const 1 X).sub hχRd))
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp; ring
  rw [hD.fderiv]
  have ht0 : 0 ≤ χR X := B.χ_nonneg _
  have ht1 : χR X ≤ 1 := B.χ_le_one _
  -- bounds on the two pieces
  have h1 : ‖χR X • fderiv ℝ sf X‖ ≤ max K1 0 * bracket X ^ (-B.r + 1) * (bracket X)⁻¹ := by
    have e := hK1 X
    rw [norm_iteratedFDeriv_one] at e
    rw [norm_smul, Real.norm_of_nonneg ht0]
    have e2 : bracket X ^ (-B.P.r + 1 - ((1 : ℕ) : ℝ)) = bracket X ^ (-B.r + 1) * (bracket X)⁻¹ :=
        by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hJ]; norm_num
    rw [e2] at e
    calc χR X * ‖fderiv ℝ sf X‖ ≤ 1 * ‖fderiv ℝ sf X‖ := by gcongr
      _ ≤ K1 * (bracket X ^ (-B.r + 1) * (bracket X)⁻¹) := by rw [one_mul]; exact e
      _ ≤ max K1 0 * (bracket X ^ (-B.r + 1) * (bracket X)⁻¹) := by
          gcongr; exact le_max_left _ _
      _ = _ := by ring
  have h2 : ‖(sf X - cR) • (fderiv ℝ B.χ y).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3))‖ ≤
      (max K 0 + 5 ^ ((B.r - 1) / 2)) * √5 * M * bracket X ^ (-B.r + 1) * (bracket X)⁻¹ := by
    by_cases hz : fderiv ℝ B.χ y = 0
    · rw [hz]; simp only [ContinuousLinearMap.zero_comp, smul_zero, norm_zero]; positivity
    obtain ⟨hy1, hy2⟩ := (hM y).2 hz
    have hny : ‖y‖ = R⁻¹ * ‖X‖ := by
      rw [hy, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    rw [hny] at hy1 hy2
    have hX1 : R ≤ ‖X‖ := by rwa [le_inv_mul_iff₀ hR0, mul_one] at hy1
    have hX2 : ‖X‖ ≤ 2 * R := by rw [inv_mul_le_iff₀ hR0] at hy2; linarith
    have hJR : bracket X ≤ √5 * R := by
      unfold bracket
      rw [show √5 * R = √(5 * R ^ 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hR0.le]]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X])
    have h5 : (0 : ℝ) < √5 := by positivity
    have hRinv : R⁻¹ ≤ √5 * (bracket X)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hR0]
      calc (1 : ℝ) = √5 * (bracket X)⁻¹ * (bracket X / √5) := by field_simp
        _ ≤ √5 * (bracket X)⁻¹ * R := by
          gcongr; rw [div_le_iff₀ h5]; linarith
    have hcRle : cR ≤ 5 ^ ((B.r - 1) / 2) * bracket X ^ (-B.r + 1) := by
      have e1 : R ^ (-B.r + 1) ≤ (bracket X / √5) ^ (-B.r + 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ h5]; linarith)
          (by linarith [B.P.one_lt_r])
      rw [Real.div_rpow hJ.le h5.le] at e1
      have e2 : (√5) ^ (-B.r + 1) = (5 ^ ((B.r - 1) / 2))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [e2, div_inv_eq_mul, mul_comm] at e1
      exact e1
    have hsfX : |sf X - cR| ≤ (max K 0 + 5 ^ ((B.r - 1) / 2)) * bracket X ^ (-B.r + 1) := by
      have e1 := (hK X).2
      have e0 := (hK X).1
      have hsf0 : 0 ≤ sf X := le_trans (by positivity) e0
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg (le_max_right K 0) hJr.le]
      · have : K * bracket X ^ (-B.r + 1) ≤ max K 0 * bracket X ^ (-B.r + 1) := by
          gcongr; exact le_max_left _ _
        nlinarith
    rw [norm_smul, Real.norm_eq_abs]
    calc |sf X - cR| * ‖(fderiv ℝ B.χ y).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3))‖
        ≤ |sf X - cR| * (‖fderiv ℝ B.χ y‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((max K 0 + 5 ^ ((B.r - 1) / 2)) * bracket X ^ (-B.r + 1)) * (M * R⁻¹) := by
          gcongr
          · exact (hM y).1
          · rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
            exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      _ ≤ ((max K 0 + 5 ^ ((B.r - 1) / 2)) * bracket X ^ (-B.r + 1)) * (M * (√5 * (bracket X)⁻¹)) :=
          by
          gcongr
      _ = _ := by ring
  have hcs := (hb B' ⟨hP, hχ⟩ s X).1
  calc ‖(sf X - cR) • (fderiv ℝ B.χ y).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)) +
        χR X • fderiv ℝ sf X‖
      ≤ A * bracket X ^ (-B.r + 1) * (bracket X)⁻¹ := by
        refine (norm_add_le _ _).trans ?_
        rw [hA]; nlinarith [h1, h2]
    _ ≤ A * (B'.Cs s X / c) * (bracket X)⁻¹ := by
        gcongr; rw [le_div_iff₀ hc]; linarith
    _ = A / c * B'.Cs s X * (bracket X)⁻¹ := by ring


/-- `φ₁ ≍ ⟨X⟩` and `|∇φ₁| ≲ 1`. -/
theorem phi_bounds (Wt : SpatialWeight) : ∃ c C C1 : ℝ, 0 < c ∧ 0 ≤ C1 ∧ ∀ X,
    c * bracket X ≤ Wt.φ X ∧ Wt.φ X ≤ C * bracket X ∧ ‖fderiv ℝ Wt.φ X‖ ≤ C1 := by
  obtain ⟨c, C, hc, h⟩ := Wt.comparable
  obtain ⟨C1, h1⟩ := Wt.deriv_le 1
  refine ⟨c, C, max C1 0, hc, le_max_right _ _, fun X => ⟨(h X).1, (h X).2, ?_⟩⟩
  have e := h1 X
  rw [norm_iteratedFDeriv_one] at e
  simp only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one] at e
  exact e.trans (le_max_left _ _)


/-- `(n • x ^ (n - 1)) * x` equals `n * x ^ n`. -/
theorem nsmul_pow_pred_mul (x : ℝ) (n : ℕ) : (n • x ^ (n - 1)) * x = n * x ^ n := by
  rcases n with _ | n
  · simp
  · simp [nsmul_eq_mul, pow_succ]; ring

/-- `|∇(φ₁^a C̄_s^b)| ≲ φ₁^a C̄_s^b ⟨X⟩⁻¹`. -/
theorem fderiv_weight_le (Wt : SpatialWeight) (a b : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
      ‖fderiv ℝ (fun Y => Wt.φ Y ^ a * B'.Cs s Y ^ b) X‖ ≤
        C * (Wt.φ X ^ a * B'.Cs s X ^ b) * (bracket X)⁻¹ := by
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := phi_bounds Wt
  obtain ⟨CC, hCC, hCs⟩ := Cs_fderiv_le B
  refine ⟨a * (C1 / cφ) + b * CC, by positivity, fun B' hB' s hs X => ?_⟩
  have hJ := bracket_pos X
  have hφ0 : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hcφ hJ) (hφ X).1
  have hC0 : 0 < B'.Cs s X := B'.Cs_pos s X
  have hφd : DifferentiableAt ℝ Wt.φ X := Wt.contDiff.differentiable (by simp) X
  have hCd : DifferentiableAt ℝ (B'.Cs s) X := (contDiff_Cs B' s).differentiable (by simp) X
  have hD : HasFDerivAt (fun Y => Wt.φ Y ^ a * B'.Cs s Y ^ b) _ X :=
    (hφd.hasFDerivAt.pow a).mul (hCd.hasFDerivAt.pow b)
  rw [hD.fderiv]
  set φ := Wt.φ X
  set c := B'.Cs s X
  have e1 : ‖(a • φ ^ (a - 1)) • fderiv ℝ Wt.φ X‖ ≤ a * (C1 / cφ) * φ ^ a * (bracket X)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖fderiv ℝ Wt.φ X‖ ≤ C1 / cφ * φ * (bracket X)⁻¹ := by
      refine (hφ X).2.2.trans ?_
      rw [show C1 / cφ * φ * (bracket X)⁻¹ = C1 * (φ / (cφ * bracket X)) by field_simp]
      refine le_mul_of_one_le_right hC1 ?_
      rw [one_le_div (by positivity)]; exact (hφ X).1
    calc (a • φ ^ (a - 1)) * ‖fderiv ℝ Wt.φ X‖
        ≤ (a • φ ^ (a - 1)) * (C1 / cφ * φ * (bracket X)⁻¹) := by gcongr
      _ = (a • φ ^ (a - 1) * φ) * (C1 / cφ) * (bracket X)⁻¹ := by ring
      _ = _ := by rw [nsmul_pow_pred_mul]; ring
  have e2 : ‖(b • c ^ (b - 1)) • fderiv ℝ (B'.Cs s) X‖ ≤ b * CC * c ^ b * (bracket X)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (b • c ^ (b - 1)) * ‖fderiv ℝ (B'.Cs s) X‖
        ≤ (b • c ^ (b - 1)) * (CC * c * (bracket X)⁻¹) := by gcongr; exact hCs B' hB' s hs X
      _ = (b • c ^ (b - 1) * c) * CC * (bracket X)⁻¹ := by ring
      _ = _ := by rw [nsmul_pow_pred_mul]; ring
  have hpa : 0 ≤ φ ^ a := by positivity
  have hpb : 0 ≤ c ^ b := by positivity
  calc ‖φ ^ a • (b • c ^ (b - 1)) • fderiv ℝ (B'.Cs s) X +
        c ^ b • (a • φ ^ (a - 1)) • fderiv ℝ Wt.φ X‖
      ≤ φ ^ a * ‖(b • c ^ (b - 1)) • fderiv ℝ (B'.Cs s) X‖ +
        c ^ b * ‖(a • φ ^ (a - 1)) • fderiv ℝ Wt.φ X‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul (φ ^ a), norm_smul (c ^ b), Real.norm_of_nonneg hpa,
          Real.norm_of_nonneg hpb]
    _ ≤ φ ^ a * (b * CC * c ^ b * (bracket X)⁻¹) + c ^ b * (a * (C1 / cφ) * φ ^ a *
        (bracket X)⁻¹) := by
        gcongr
    _ = _ := by ring


/-- `|V| ≲ C̄_s ⟨V̊⟩`. -/
theorem norm_V_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s X V,
    ‖V‖ ≤ K * B'.Cs s X * bracket (B'.Vring s X V) := by
  obtain ⟨KU, hKU, hU⟩ := Ubar_le B
  refine ⟨KU + 1, by positivity, fun B' hB' s X V => ?_⟩
  have hCs : 0 < B'.Cs s X := B'.Cs_pos s X
  have hj : 1 ≤ bracket (B'.Vring s X V) := one_le_bracket _
  have e : V = B'.Ubar X + B'.Cs s X • B'.Vring s X V := by
    rw [Vring, smul_smul, mul_inv_cancel₀ hCs.ne', one_smul]; abel
  have hVr : ‖B'.Vring s X V‖ ≤ bracket (B'.Vring s X V) := norm_le_bracket _
  have hUb := hU B' hB' s X
  calc ‖V‖ = ‖B'.Ubar X + B'.Cs s X • B'.Vring s X V‖ := by rw [← e]
    _ ≤ ‖B'.Ubar X‖ + B'.Cs s X * ‖B'.Vring s X V‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hCs.le]
    _ ≤ KU * B'.Cs s X * bracket (B'.Vring s X V) + B'.Cs s X * bracket (B'.Vring s X V) := by
        gcongr
        calc ‖B'.Ubar X‖ ≤ KU * B'.Cs s X * 1 := by rw [mul_one]; exact hUb
          _ ≤ _ := by gcongr
    _ = _ := by ring


/-- A family of smooth functions `f j` with `‖Dᵏ f j‖ ≲ₖ F j ⟨X⟩^{−k}`, uniformly over `j ∈ P`
(the class `F` of BCGJVY App. C, with a weight). -/
def SymbFam {ι : Type*} (P : ι → Prop) (f F : ι → Vel 3 → ℝ) : Prop :=
  (∀ j, P j → ContDiff ℝ ∞ (f j)) ∧ ∀ k : ℕ, ∃ A : ℝ, ∀ j, P j → ∀ X,
    ‖iteratedFDeriv ℝ k (f j) X‖ ≤ A * F j X * (bracket X)⁻¹ ^ k

/-- Products of uniform symbol families are bounded by the product of their order functions. -/
theorem SymbFam.mul {ι : Type*} {P : ι → Prop} {f F g G : ι → Vel 3 → ℝ}
    (hf : SymbFam P f F) (hg : SymbFam P g G) (hF : ∀ j X, 0 ≤ F j X)
    (hG : ∀ j X, 0 ≤ G j X) :
    SymbFam P (fun j X => f j X * g j X) (fun j X => F j X * G j X) := by
  refine ⟨fun j hj => (hf.1 j hj).mul (hg.1 j hj), fun k => ?_⟩
  choose A hA using hf.2
  choose B hB using hg.2
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (|A i| * |B (k - i)|),
    fun j hj X => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (hf.1 j hj) (hg.1 j hj) X
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := by simp at hi; omega
  have hJ : 0 ≤ (bracket X)⁻¹ := inv_nonneg.2 (bracket_pos X).le
  have e : (bracket X)⁻¹ ^ k = (bracket X)⁻¹ ^ i * (bracket X)⁻¹ ^ (k - i) := by
    rw [← pow_add]; congr 1; omega
  have h1 : ‖iteratedFDeriv ℝ i (f j) X‖ ≤ |A i| * F j X * (bracket X)⁻¹ ^ i :=
    (hA i j hj X).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hF j X)) (pow_nonneg hJ _))
  have h2 : ‖iteratedFDeriv ℝ (k - i) (g j) X‖ ≤ |B (k - i)| * G j X * (bracket X)⁻¹ ^ (k - i) :=
    (hB (k - i) j hj X).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hG j X)) (pow_nonneg hJ _))
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f j) X‖ * ‖iteratedFDeriv ℝ (k - i) (g j) X‖
      ≤ (k.choose i : ℝ) * (|A i| * F j X * (bracket X)⁻¹ ^ i) *
          (|B (k - i)| * G j X * (bracket X)⁻¹ ^ (k - i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) (hF j X))
            (pow_nonneg hJ _)))
    _ = _ := by rw [e]; ring

/-- The derivatives of `fun _ _ => 1` satisfy the symbol bounds with weight `fun _ _ => 1`
uniformly on `P`. -/
theorem SymbFam.one {ι : Type*} (P : ι → Prop) :
    SymbFam P (fun _ _ => 1) (fun _ _ => 1) := by
  refine ⟨fun _ _ => contDiff_const, fun k => ⟨1, fun j _ X => ?_⟩⟩
  have hJ : 0 ≤ (bracket X)⁻¹ ^ k := pow_nonneg (inv_nonneg.2 (bracket_pos X).le) k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iteratedFDeriv_const_of_ne hk.ne']; simpa using hJ

/-- Assume the derivatives of `f` satisfy the symbol bounds with weight `F` uniformly on `P` and
`∀ j X, 0 ≤ F j X`. Then the derivatives of `fun j X => f j X ^ n` satisfy the symbol bounds with
weight `fun j X => F j X ^ n` uniformly on `P`. -/
theorem SymbFam.pow {ι : Type*} {P : ι → Prop} {f F : ι → Vel 3 → ℝ} (hf : SymbFam P f F)
    (hF : ∀ j X, 0 ≤ F j X) (n : ℕ) :
    SymbFam P (fun j X => f j X ^ n) (fun j X => F j X ^ n) := by
  induction n with
  | zero => simpa using SymbFam.one P
  | succ n ih =>
    have := ih.mul hf (fun j X => pow_nonneg (hF j X) n) hF
    simpa [pow_succ] using this

/-- `φ₁` is in the class: `|Dᵏφ₁| ≲ φ₁ ⟨X⟩^{−k}`. -/
theorem symb_phi {ι : Type*} (P : ι → Prop) (Wt : SpatialWeight) :
    SymbFam P (fun _ => Wt.φ) (fun _ => Wt.φ) := by
  obtain ⟨c, C, hc, hφ⟩ := Wt.comparable
  refine ⟨fun _ _ => Wt.contDiff, fun k => ?_⟩
  obtain ⟨Ck, hCk⟩ := Wt.deriv_le k
  refine ⟨|Ck| * c⁻¹ ^ k, fun _ _ X => ?_⟩
  have hJ := bracket_pos X
  have hφ0 : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hc hJ) (hφ X).1
  have e : Wt.φ X ^ (1 - (k : ℝ)) = Wt.φ X * (Wt.φ X)⁻¹ ^ k := by
    rw [Real.rpow_sub hφ0, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  have h1 : (Wt.φ X)⁻¹ ≤ c⁻¹ * (bracket X)⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (mul_pos hc hJ) (hφ X).1
  calc ‖iteratedFDeriv ℝ k Wt.φ X‖ ≤ Ck * Wt.φ X ^ (1 - (k : ℝ)) := hCk X
    _ ≤ |Ck| * (Wt.φ X * (Wt.φ X)⁻¹ ^ k) := by
        rw [e]
        exact mul_le_mul_of_nonneg_right (le_abs_self _)
          (mul_nonneg hφ0.le (pow_nonneg (inv_nonneg.2 hφ0.le) k))
    _ ≤ |Ck| * (Wt.φ X * (c⁻¹ * (bracket X)⁻¹) ^ k) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Derivatives of a rescaled cutoff `ψ(R⁻¹ X)` (`ψ` locally constant off `1 ≤ |y| ≤ 2`). -/
theorem cutoff_deriv (ψ : Vel 3 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hloc : ∀ y : Vel 3, (‖y‖ < 1 ∨ 2 < ‖y‖) → ∃ c, ψ =ᶠ[nhds y] fun _ => c) {k : ℕ}
    (hk : k ≠ 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 1 ≤ R → ∀ X : Vel 3,
      ‖iteratedFDeriv ℝ k (fun Z => ψ (R⁻¹ • Z)) X‖ ≤ M * (bracket X)⁻¹ ^ k ∧
      (iteratedFDeriv ℝ k (fun Z => ψ (R⁻¹ • Z)) X ≠ 0 → bracket X ≤ √5 * R) := by
  have hc : Continuous (iteratedFDeriv ℝ k ψ) :=
    hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vel 3) 2).exists_bound_of_continuousOn
    hc.continuousOn
  have hzero : ∀ y : Vel 3, (‖y‖ < 1 ∨ 2 < ‖y‖) → iteratedFDeriv ℝ k ψ y = 0 := by
    intro y hy
    obtain ⟨c, hc⟩ := hloc y hy
    rw [(hc.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_const_of_ne hk]
    rfl
  refine ⟨max M 0 * √5 ^ k, by positivity, fun R hR X => ?_⟩
  have hR0 : 0 < R := by linarith
  set L : Vel 3 →L[ℝ] Vel 3 := R⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)
  have hL : (fun Z => ψ (R⁻¹ • Z)) = ψ ∘ L := rfl
  have hLn : ‖L‖ ≤ R⁻¹ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  rw [hL, L.iteratedFDeriv_comp_right hψ X (by exact_mod_cast le_top)]
  by_cases hz : iteratedFDeriv ℝ k ψ (L X) = 0
  · have h0 : (iteratedFDeriv ℝ k ψ (L X)).compContinuousLinearMap (fun _ => L) = 0 := by
      rw [hz]; ext m; simp
    rw [h0, norm_zero]
    exact ⟨by have := bracket_pos X; positivity, fun h => absurd rfl h⟩
  have hy : 1 ≤ ‖L X‖ ∧ ‖L X‖ ≤ 2 := by
    by_contra h
    rw [not_and_or, not_le, not_le] at h
    exact hz (hzero _ h)
  have hny : ‖L X‖ = R⁻¹ * ‖X‖ := by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      norm_inv, Real.norm_of_nonneg hR0.le]
  rw [hny] at hy
  have hX2 : ‖X‖ ≤ 2 * R := by have := hy.2; rw [inv_mul_le_iff₀ hR0] at this; linarith
  have hJR : bracket X ≤ √5 * R := by
    unfold bracket
    rw [show √5 * R = √(5 * R ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hR0.le]]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X])
  have hJ := bracket_pos X
  have hRinv : R⁻¹ ≤ √5 * (bracket X)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hR0]
    calc (1 : ℝ) = √5 * (bracket X)⁻¹ * (bracket X / √5) := by field_simp
      _ ≤ √5 * (bracket X)⁻¹ * R := by
        gcongr; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨?_, fun _ => hJR⟩
  calc ‖(iteratedFDeriv ℝ k ψ (L X)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ k ψ (L X)‖ * ∏ _i : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ max M 0 * ∏ _i : Fin k, (√5 * (bracket X)⁻¹) := by
        gcongr
        · exact (hM _ (by rw [Metric.mem_closedBall, dist_zero_right, hny]; linarith)).trans
            (le_max_left _ _)
        · exact hLn.trans hRinv
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]; ring

/-- `R^{−r+1} ≲ ⟨X⟩^{−r+1}` where `⟨X⟩ ≤ √5 R`. -/
theorem rpow_le_of_bracket_le {R : ℝ} (_hR : 0 < R) {X : Vel 3} (hJR : bracket X ≤ √5 * R) :
    R ^ (-B.r + 1) ≤ 5 ^ ((B.r - 1) / 2) * bracket X ^ (-B.r + 1) := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have hJ := bracket_pos X
  have e1 : R ^ (-B.r + 1) ≤ (bracket X / √5) ^ (-B.r + 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ h5]; linarith)
      (by linarith [B.P.one_lt_r])
  rw [Real.div_rpow hJ.le h5.le] at e1
  have e2 : (√5) ^ (-B.r + 1) = (5 ^ ((B.r - 1) / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  rw [e2, div_inv_eq_mul, mul_comm] at e1
  exact e1

/-- The index set of the uniform estimates: siblings `B'` of `B` and times `s ≥ 0`. -/
def Adm (j : Background × ℝ) : Prop := B.Sibling j.1 ∧ 0 ≤ j.2

/-- For every `y : Vel 3`, if the norm of `y` is strictly less than `1` or `2` is strictly less
than the norm of `y`, then there exists `c` such that `B.χ` agrees with the map `fun _ => c`
eventually along `nhds y`. -/
theorem locConst_χ : ∀ y : Vel 3, (‖y‖ < 1 ∨ 2 < ‖y‖) → ∃ c, B.χ =ᶠ[nhds y] fun _ => c := by
  intro y hy
  rcases hy with hy | hy
  · refine ⟨1, ?_⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact B.χ_eq_one z (le_of_lt hz)
  · refine ⟨0, ?_⟩
    filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_norm).mem_nhds hy] with z hz
    exact B.χ_eq_zero z (le_of_lt hz)

/-- `C̄_s` is in the class: `|Dᵏ C̄_s| ≲ₖ C̄_s ⟨X⟩^{−k}`, uniformly over siblings and `s ≥ 0`
((3.1a) and the cutoff; cf. BCGJVY Lemma 3.2). -/
theorem symb_Cs : SymbFam (Adm B) (fun j => j.1.Cs j.2) (fun j => j.1.Cs j.2) := by
  refine ⟨fun j _ => contDiff_Cs j.1 j.2, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, fun j _ X => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (j.1.Cs_pos j.2 X).le]; simp
  obtain ⟨c, Kc, hc, hKc, hb⟩ := Cs_bounds B
  choose Ksd hKsd using B.P.sound_decay
  have hlocψ : ∀ y : Vel 3, (‖y‖ < 1 ∨ 2 < ‖y‖) →
      ∃ c, (fun y => 1 - B.χ y) =ᶠ[nhds y] fun _ => c := by
    intro y hy
    obtain ⟨c, hc⟩ := locConst_χ B y hy
    exact ⟨1 - c, hc.mono fun z hz => by simp [hz]⟩
  choose Mχ hMχ0 hMχ using fun i (hi : i ≠ 0) => cutoff_deriv B.χ B.contDiff_χ (locConst_χ B) hi
  obtain ⟨Mψ, hMψ0, hMψ⟩ := cutoff_deriv (fun y => 1 - B.χ y)
    (contDiff_const.sub B.contDiff_χ) hlocψ hk.ne'
  set Mχ' : ℕ → ℝ := fun i => if h : i = 0 then 1 else Mχ i h with hMχ'
  have hMχ'0 : ∀ i, 0 ≤ Mχ' i := fun i => by
    simp only [hMχ']; split_ifs with h
    · exact zero_le_one
    · exact hMχ0 i h
  set A : ℝ := (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (|Ksd i| * Mχ' (k - i))) +
    5 ^ ((B.r - 1) / 2) * Mψ with hA
  refine ⟨A / c, fun j hj X => ?_⟩
  obtain ⟨B', s⟩ := j
  obtain ⟨⟨hP, hχ⟩, hs⟩ : B.Sibling B' ∧ 0 ≤ s := hj
  simp only
  have hr : B'.r = B.r := by show B'.P.r = B.P.r; rw [hP]
  set R := B'.Rs s with hRdef
  have hR1 : 1 ≤ R := one_le_Rs B' hs
  have hR0 : 0 < R := by linarith
  set sf := soundField B.P.C with hsf
  set cR := R ^ (-B.r + 1) with hcR
  have hcR0 : 0 < cR := rpow_pos_of_pos hR0 _
  set χR : Vel 3 → ℝ := fun Z => B.χ (R⁻¹ • Z) with hχR
  set ψR : Vel 3 → ℝ := fun Z => (fun y => 1 - B.χ y) (R⁻¹ • Z) with hψR
  have hJ := bracket_pos X
  have hJi : 0 ≤ (bracket X)⁻¹ := inv_nonneg.2 hJ.le
  set J := bracket X ^ (-B.r + 1) with hJdef
  have hJ0 : 0 < J := rpow_pos_of_pos hJ _
  have hCs : B'.Cs s = (fun Z => sf Z * χR Z) + cR • ψR := by
    funext Z; simp only [Cs, hP, hχ, hr, hsf, hχR, hψR, hcR, hRdef, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have hsfc : ContDiff ℝ ∞ sf := B.P.contDiff_sound
  have hχc : ContDiff ℝ ∞ χR := B.contDiff_χ.comp (contDiff_id.const_smul _)
  have hψc : ContDiff ℝ ∞ ψR := (contDiff_const.sub B.contDiff_χ).comp (contDiff_id.const_smul _)
  have hkle : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hA1 : ContDiffAt ℝ k (fun Z => sf Z * χR Z) X := (hsfc.mul hχc).contDiffAt.of_le hkle
  have hA2 : ContDiffAt ℝ k (cR • ψR) X := (hψc.const_smul cR).contDiffAt.of_le hkle
  conv_lhs => rw [hCs, _root_.iteratedFDeriv_add_apply hA1 hA2,
    iteratedFDeriv_const_smul_apply (hψc.contDiffAt.of_le hkle)]
  -- the two pieces
  have h1 : ‖iteratedFDeriv ℝ k (fun Z => sf Z * χR Z) X‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (|Ksd i| * Mχ' (k - i))) * J *
        (bracket X)⁻¹ ^ k := by
    refine (norm_iteratedFDeriv_mul_le hsfc hχc X hkle).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hik : i ≤ k := by simp at hi; omega
    have e : (bracket X)⁻¹ ^ k = (bracket X)⁻¹ ^ i * (bracket X)⁻¹ ^ (k - i) := by
      rw [← pow_add]; congr 1; omega
    have hs1 : ‖iteratedFDeriv ℝ i sf X‖ ≤ |Ksd i| * J * (bracket X)⁻¹ ^ i := by
      have e1 := hKsd i X
      have e2 : bracket X ^ (-B.P.r + 1 - (i : ℝ)) = J * (bracket X)⁻¹ ^ i := by
        rw [Real.rpow_sub hJ, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
      rw [e2] at e1
      refine e1.trans ?_
      have hp : 0 ≤ J * (bracket X)⁻¹ ^ i := mul_nonneg hJ0.le (pow_nonneg hJi _)
      nlinarith [le_abs_self (Ksd i)]
    have hs2 : ‖iteratedFDeriv ℝ (k - i) χR X‖ ≤ Mχ' (k - i) * (bracket X)⁻¹ ^ (k - i) := by
      by_cases h0 : k - i = 0
      · rw [h0, norm_iteratedFDeriv_zero]
        simp only [hMχ', dite_true, pow_zero, mul_one, Real.norm_eq_abs]
        rw [abs_of_nonneg (B.χ_nonneg _)]; exact B.χ_le_one _
      · simp only [hMχ', h0, dite_false]
        exact (hMχ (k - i) h0 R hR1 X).1
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i sf X‖ * ‖iteratedFDeriv ℝ (k - i) χR X‖
        ≤ (k.choose i : ℝ) * (|Ksd i| * J * (bracket X)⁻¹ ^ i) *
          (Mχ' (k - i) * (bracket X)⁻¹ ^ (k - i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg _)) hs2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) hJ0.le)
              (pow_nonneg hJi _)))
      _ = _ := by rw [e]; ring
  have h2 : ‖cR • iteratedFDeriv ℝ k ψR X‖ ≤ 5 ^ ((B.r - 1) / 2) * Mψ * J * (bracket X)⁻¹ ^ k := by
    rw [norm_smul, Real.norm_of_nonneg hcR0.le]
    by_cases hz : iteratedFDeriv ℝ k ψR X = 0
    · rw [hz, norm_zero, mul_zero]; positivity
    obtain ⟨hb1, hb2⟩ := hMψ R hR1 X
    have hcRle := rpow_le_of_bracket_le B hR0 (hb2 hz)
    calc cR * ‖iteratedFDeriv ℝ k ψR X‖ ≤ (5 ^ ((B.r - 1) / 2) * J) * (Mψ * (bracket X)⁻¹ ^ k) :=
          mul_le_mul hcRle hb1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hcs := (hb B' ⟨hP, hχ⟩ s X).1
  calc ‖iteratedFDeriv ℝ k (fun Z => sf Z * χR Z) X + cR • iteratedFDeriv ℝ k ψR X‖
      ≤ A * J * (bracket X)⁻¹ ^ k := by
        refine (norm_add_le _ _).trans ?_
        rw [hA]; nlinarith [h1, h2]
    _ ≤ A * (B'.Cs s X / c) * (bracket X)⁻¹ ^ k := by
        have hA0 : 0 ≤ A := by
          rw [hA]
          refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
          exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) (hMχ'0 _))
        gcongr; rw [le_div_iff₀ hc]; linarith
    _ = A / c * B'.Cs s X * (bracket X)⁻¹ ^ k := by ring

/-- `x ↦ x^p` is smooth on `(0, ∞)`. -/
theorem contDiffOn_rpow_Ioi (p : ℝ) : ContDiffOn ℝ ∞ (fun y : ℝ => y ^ p) (Ioi 0) :=
  fun _ hy => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt

/-- `V̊` is jointly smooth. -/
theorem contDiff_Vring (B' : Background) (s : ℝ) :
    ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B'.Vring s p.1 p.2) := by
  have hC : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => (B'.Cs s p.1)⁻¹) :=
    ((contDiff_Cs B' s).comp contDiff_fst).inv fun p => (B'.Cs_pos s p.1).ne'
  have hU : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B'.Ubar p.1) :=
    B'.P.contDiff_vel.comp contDiff_fst
  exact hC.smul (contDiff_snd.sub hU)

end SpAux


/-- `√M₁` and `M₁^{−1/2}` are jointly smooth. -/
theorem SpAux.sm_M1 (B' : Background) (s : ℝ) :
    ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B'.M1 s p.1 p.2) ∧
      ∀ p : Vel 3 × Vel 3, 0 < B'.M1 s p.1 p.2 := by
  have hpos : ∀ p : Vel 3 × Vel 3, 0 < B'.M1 s p.1 p.2 := fun p => by
    rw [M1_eq_mu]; unfold mu maxwellian
    have := B'.Cs_pos s p.1
    positivity
  refine ⟨?_, hpos⟩
  have e : (fun p : Vel 3 × Vel 3 => B'.M1 s p.1 p.2) = fun p =>
      (B'.Cs s p.1)⁻¹ ^ 3 * ((2 * π * (3 / 5)) ^ (-((3 : ℕ) : ℝ) / 2) *
        Real.exp (-‖B'.Vring s p.1 p.2‖ ^ 2 / (2 * (3 / 5)))) := by
    funext p; rw [M1_eq_mu]; unfold mu maxwellian; simp
  rw [e]
  have hC : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => (B'.Cs s p.1)⁻¹) :=
    ((SpAux.contDiff_Cs B' s).comp contDiff_fst).inv fun p => (B'.Cs_pos s p.1).ne'
  exact (hC.pow 3).mul (contDiff_const.mul (Real.contDiff_exp.comp
    ((((contDiff_norm_sq ℝ).comp (SpAux.contDiff_Vring B' s)).neg).div_const _)))

end Background

end KineticTheory.Implosion

import PDEResLib.KineticTheory.Implosion.MicroLinear.Transport

/-!
# The `Y_η` energy identity for one weighted derivative

`d/ds ‖D_{α,β} g(s)‖²_{Y_η} = ∫∫ ⟨X⟩^η · 2 D_{α,β}g ∂_s D_{α,β}g` along regular families
(`Background.hasDerivAt_YNormSq_Dab_full`), with the continuity of `∂_s D_{α,β} g(s)` and the
integrability of the integrand (needed by `transport_term_ge`), and its auxiliary lemmas
(`hasDerivAt_integral_weighted_sq`, `measurable_biSup_ofReal`, `le_toReal_biSup`,
`Background.Cs_time_le`). `EnergyIdentity.lean` derives `Background.hasDerivAt_YNormSq_Dab`.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos continuous_bracket norm_le_bracket one_le_bracket)


/-! ### Abstract dominated differentiation -/

/-- **Dominated differentiation of a weighted square integral**: if `w ≥ 0`,
`F(·, x)` has derivative `F'(·, x)` on `ball s ε` and `w F(τ)²`, `w F'(τ)²` are dominated there
by an integrable `A`, then `d/ds ∫ w F(s)² = ∫ w · 2 F(s) F'(s)`. -/
theorem hasDerivAt_integral_weighted_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {F F' : ℝ → α → ℝ} {s ε : ℝ} (hε : 0 < ε) {A : α → ℝ}
    (hA : Integrable A μ)
    (hm : ∀ τ ∈ ball s ε, AEStronglyMeasurable (fun x ↦ w x * F τ x ^ 2) μ)
    (hm' : AEStronglyMeasurable (fun x ↦ w x * (2 * F s x * F' s x)) μ)
    (hd : ∀ x, ∀ τ ∈ ball s ε, HasDerivAt (fun τ ↦ F τ x) (F' τ x) τ)
    (hb : ∀ᵐ x ∂μ, ∀ τ ∈ ball s ε, w x * F τ x ^ 2 ≤ A x ∧ w x * F' τ x ^ 2 ≤ A x) :
    Integrable (fun x ↦ w x * (2 * F s x * F' s x)) μ ∧
    HasDerivAt (fun τ ↦ ∫ x, w x * F τ x ^ 2 ∂μ) (∫ x, w x * (2 * F s x * F' s x) ∂μ) s := by
  have hs : s ∈ ball s ε := mem_ball_self hε
  have hFm : ∀ᶠ τ in 𝓝 s, AEStronglyMeasurable (fun x ↦ w x * F τ x ^ 2) μ :=
    eventually_of_mem (ball_mem_nhds s hε) hm
  have hint : Integrable (fun x ↦ w x * F s x ^ 2) μ := by
    refine hA.mono' (hm s hs) (hb.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw x) (sq_nonneg _))]
    exact (hx s hs).1
  have hbd : ∀ᵐ x ∂μ, ∀ τ ∈ ball s ε, ‖w x * (2 * F τ x * F' τ x)‖ ≤ 2 * A x := by
    refine hb.mono fun x hx τ hτ ↦ ?_
    obtain ⟨h1, h2⟩ := hx τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
    have : |2 * F τ x * F' τ x| ≤ F τ x ^ 2 + F' τ x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (F τ x + F' τ x),
        sq_nonneg (F τ x - F' τ x)]
    calc w x * |2 * F τ x * F' τ x| ≤ w x * (F τ x ^ 2 + F' τ x ^ 2) :=
          mul_le_mul_of_nonneg_left this (hw x)
      _ ≤ 2 * A x := by nlinarith
  have hdiff : ∀ᵐ x ∂μ, ∀ τ ∈ ball s ε,
      HasDerivAt (fun τ ↦ w x * F τ x ^ 2) (w x * (2 * F τ x * F' τ x)) τ := by
    refine Eventually.of_forall fun x τ hτ ↦ ?_
    have h := ((hd x τ hτ).pow 2).const_mul (w x)
    exact h.congr_deriv (by norm_num)
  obtain ⟨h1, h2⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s hε) hFm
    hint hm' hbd (hA.const_mul 2) hdiff
  exact ⟨h1, h2⟩


/-- The supremum over `τ ∈ S` of continuous functions is measurable (lower semicontinuity). -/
theorem measurable_biSup_ofReal {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {h : ℝ → Z → ℝ} (hc : ∀ τ, Continuous (h τ)) (S : Set ℝ) :
    Measurable fun z ↦ ⨆ τ ∈ S, ENNReal.ofReal (h τ z) :=
  (lowerSemicontinuous_biSup (p := fun τ ↦ τ ∈ S) fun τ _ ↦
    (ENNReal.continuous_ofReal.comp (hc τ)).lowerSemicontinuous).measurable

/-- A member of a finite supremum is below its real value. -/
theorem le_toReal_biSup {S : Set ℝ} {f : ℝ → ℝ}
    (hfin : (⨆ τ ∈ S, ENNReal.ofReal (f τ)) ≠ ⊤) {τ : ℝ} (hτ : τ ∈ S) :
    f τ ≤ (⨆ τ ∈ S, ENNReal.ofReal (f τ)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1
    (le_iSup₂ (f := fun τ (_ : τ ∈ S) ↦ ENNReal.ofReal (f τ)) τ hτ)


namespace Background

variable (B : Background) (Wt : SpatialWeight)

/-- `|∂_s C̄_s| ≲ C̄_s`, uniformly in `s ≥ 0` and `X` (from `Cs_ss_le` and `Cs_fderiv_le`). -/
theorem Cs_time_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, 0 ≤ s → ∀ X,
    |fderiv ℝ (fun p : ℝ × Vel 3 ↦ B.Cs p.1 p.2) (s, X) (1, 0)| ≤ K * B.Cs s X := by
  obtain ⟨K, hK0, hK⟩ := SpAux.Cs_ss_le B
  obtain ⟨CC, hCC0, hCC⟩ := SpAux.Cs_fderiv_le B
  have hsib : B.Sibling B := ⟨rfl, rfl⟩
  refine ⟨K + |B.cx| * CC + |B.cv|, by positivity, fun s hs X ↦ ?_⟩
  have hC := B.Cs_pos s X
  have hj := bracket_pos X
  have hj1 : (bracket X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_bracket X)
  have h1 := hK B hsib s hs X
  have h2 : |fderiv ℝ (B.Cs s) X X| ≤ CC * B.Cs s X := by
    calc |fderiv ℝ (B.Cs s) X X| ≤ ‖fderiv ℝ (B.Cs s) X‖ * ‖X‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ CC * B.Cs s X * (bracket X)⁻¹ * bracket X :=
          mul_le_mul (hCC B hsib s hs X) (norm_le_bracket X) (norm_nonneg _)
            (by positivity)
      _ = CC * B.Cs s X := by field_simp
  have h3 : K * B.Cs s X * (bracket X)⁻¹ ≤ K * B.Cs s X :=
    mul_le_of_le_one_right (by positivity) hj1
  have h4 : |B.cx * fderiv ℝ (B.Cs s) X X| ≤ |B.cx| * (CC * B.Cs s X) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h5 : |B.cv * B.Cs s X| = |B.cv| * B.Cs s X := by rw [abs_mul, abs_of_pos hC]
  have a1 := abs_le.1 (h1.trans h3)
  have a2 := abs_le.1 h4
  have a3 := abs_le.1 (le_of_eq h5)
  have e : (K + |B.cx| * CC + |B.cv|) * B.Cs s X =
      K * B.Cs s X + |B.cx| * (CC * B.Cs s X) + |B.cv| * B.Cs s X := by ring
  rw [e, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- If `0 < C ≤ K` and `|c'| ≤ K₁ C`, then `(b C ^ (b - 1) c') ^ 2 ≤ b ^ 2 K₁ ^ 2 K ^ (2 b)`: the
bound of the time derivative of the weight `C ^ b`. -/
private theorem sq_mul_pow_sub_one_mul_le (b : ℕ) {C K K1 c' : ℝ} (hC : 0 < C) (hCK : C ≤ K)
    (hK1 : 0 ≤ K1) (hc' : |c'| ≤ K1 * C) :
    (b * C ^ (b - 1) * c') ^ 2 ≤ b ^ 2 * K1 ^ 2 * K ^ (2 * b) := by
  have hbC : (b : ℝ) * C ^ (b - 1) * C = b * C ^ b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · rw [hb0]; simp
    · rw [mul_assoc, pow_sub_one_mul hb0.ne']
  have h1 : |(b : ℝ) * C ^ (b - 1) * c'| ≤ b * K1 * K ^ b := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b * C ^ (b - 1))]
    calc (b : ℝ) * C ^ (b - 1) * |c'| ≤ b * C ^ (b - 1) * (K1 * C) :=
          mul_le_mul_of_nonneg_left hc' (by positivity)
      _ = K1 * (b * C ^ b) := by rw [← hbC]; ring
      _ ≤ K1 * (b * K ^ b) := by gcongr
      _ = b * K1 * K ^ b := by ring
  have h2 := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
  calc _ ≤ ((b : ℝ) * K1 * K ^ b) ^ 2 := h2
    _ = _ := by ring

/-- The weight `⟨X⟩^η φ^{2a}` is at most `C_φ^{2a} ⟨X⟩^{η+2a}`, since `φ ≤ C_φ ⟨X⟩`. -/
private theorem hasDerivAt_YNormSq_Dab_full_hJφ (η : ℝ) (a : ℕ) {Cφ : ℝ}
    {z : Vel 3 × Vel 3} (hJ : 0 < bracket z.1) (hφu : Wt.φ z.1 ≤ Cφ * bracket z.1)
    (hφ0 : 0 ≤ Wt.φ z.1) :
    bracket z.1 ^ η * Wt.φ z.1 ^ (2 * a) ≤ Cφ ^ (2 * a) * bracket z.1 ^ (η + 2 * (a : ℝ)) := by
  have e : bracket z.1 ^ (η + 2 * (a : ℝ)) = bracket z.1 ^ η * bracket z.1 ^ (2 * a) := by
    rw [Real.rpow_add hJ, ← Real.rpow_natCast]; push_cast; ring_nf
  have h2 : Wt.φ z.1 ^ (2 * a) ≤ (Cφ * bracket z.1) ^ (2 * a) := pow_le_pow_left₀ hφ0 hφu _
  rw [e, mul_pow] at *
  calc bracket z.1 ^ η * Wt.φ z.1 ^ (2 * a) ≤ bracket z.1 ^ η * (Cφ ^ (2 * a) *
      bracket z.1 ^ (2 * a)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- `(up + cq)² ≤ 2Up² + 2Kq²` if `u² ≤ U` and `c² ≤ K`. -/
private theorem sq_mul_add_mul_le {u p c q U K : ℝ} (hu : u ^ 2 ≤ U) (hc : c ^ 2 ≤ K) :
    (u * p + c * q) ^ 2 ≤ 2 * U * p ^ 2 + 2 * K * q ^ 2 := by
  nlinarith [sq_nonneg (u * p - c * q), mul_le_mul_of_nonneg_right hu (sq_nonneg p),
    mul_le_mul_of_nonneg_right hc (sq_nonneg q)]

open PhaseCalc in
/-- **The `Y_η` energy identity for one weighted derivative** along a regular family: for `s > 0`,
`d/ds ‖D_{α,β} g(s)‖²_{Y_η} = ∫∫ ⟨X⟩^η · 2 D_{α,β}g(s) · ∂_s[D_{α,β} g](s)` (the weight
`C̄_s^{|β|}` of `D_{α,β}` depends on `s`; `|∂_s C̄_s| ≲ C̄_s`). Dominated differentiation with the
locally uniform bounds of `IsRegularFamily` (`j = 0, 1`). -/
theorem hasDerivAt_YNormSq_Dab_full {η : ℝ} {g : ℝ → PhaseFn} (hg : IsRegularFamily η g) {s : ℝ}
    (hs : 0 < s) (α β : MI) :
    (Continuous fun p : Vel 3 × Vel 3 ↦ deriv (fun τ ↦ B.Dab Wt τ α β (g τ) p.1 p.2) s) ∧
    Integrable (fun p : Vel 3 × Vel 3 ↦ bracket p.1 ^ η * (2 * B.Dab Wt s α β (g s) p.1 p.2 *
      deriv (fun τ ↦ B.Dab Wt τ α β (g τ) p.1 p.2) s)) (volume.prod volume) ∧
    HasDerivAt (fun τ ↦ (YNormSq η (B.Dab Wt τ α β (g τ))).toReal)
      (∫ X, ∫ V, bracket X ^ η * (2 * B.Dab Wt s α β (g s) X V *
        deriv (fun τ ↦ B.Dab Wt τ α β (g τ) X V) s)) s := by
  set a := α.abs
  set b := β.abs
  have hP : SmT (fun τ ↦ pdXV α β (g τ)) := SmT.pdXVs hg.1 α β
  set P' : ℝ → Vel 3 × Vel 3 → ℝ := fun τ z ↦
    fderiv ℝ (jtT fun τ ↦ pdXV α β (g τ)) (τ, z) (1, 0) with hP'
  set C' : ℝ → Vel 3 → ℝ := fun τ X ↦
    fderiv ℝ (fun p : ℝ × Vel 3 ↦ B.Cs p.1 p.2) (τ, X) (1, 0) with hC'
  set w : Vel 3 × Vel 3 → ℝ := fun z ↦ bracket z.1 ^ η with hw
  set F : ℝ → Vel 3 × Vel 3 → ℝ := fun τ z ↦ B.Dab Wt τ α β (g τ) z.1 z.2 with hF
  set F' : ℝ → Vel 3 × Vel 3 → ℝ := fun τ z ↦ Wt.φ z.1 ^ a *
    ((b * B.Cs τ z.1 ^ (b - 1) * C' τ z.1) * pdXV α β (g τ) z.1 z.2 +
      B.Cs τ z.1 ^ b * P' τ z) with hF'
  have hdP : ∀ τ (z : Vel 3 × Vel 3),
      HasDerivAt (fun τ ↦ pdXV α β (g τ) z.1 z.2) (P' τ z) τ :=
    fun τ z ↦ hasDerivAt_T hP τ z.1 z.2
  have hd : ∀ z, ∀ τ, HasDerivAt (fun τ ↦ F τ z) (F' τ z) τ := by
    intro z τ
    have h := (((B.hasDerivAt_Cs_time τ z.1).pow b).mul (hdP τ z)).const_mul (Wt.φ z.1 ^ a)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    · simp only [hF', hC', Pi.pow_apply]
    · simp only [hF, Dab, Pi.mul_apply, Pi.pow_apply]; ring
  -- continuity
  have cP : ∀ τ, Continuous fun z : Vel 3 × Vel 3 ↦ pdXV α β (g τ) z.1 z.2 :=
    fun τ ↦ (hP.slice τ).continuous
  have cP' : ∀ τ, Continuous (P' τ) := fun τ ↦
    ((hP.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have cC' : ∀ τ, Continuous (C' τ) := fun τ ↦
    ((B.contDiff_Cs.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have cw : Continuous w :=
    (continuous_bracket.rpow_const fun X ↦ Or.inl (bracket_pos X).ne').comp continuous_fst
  have cφ : Continuous fun z : Vel 3 × Vel 3 ↦ Wt.φ z.1 := Wt.contDiff.continuous.comp
    continuous_fst
  have cC : ∀ τ, Continuous fun z : Vel 3 × Vel 3 ↦ B.Cs τ z.1 := fun τ ↦
    (B.continuous_Cs_ml τ).comp continuous_fst
  have cF : ∀ τ, Continuous (F τ) := fun τ ↦ ((cφ.pow a).mul ((cC τ).pow b)).mul (cP τ)
  have cF' : Continuous (F' s) := (cφ.pow a).mul ((((continuous_const.mul ((cC s).pow _)).mul
    ((cC' s).comp continuous_fst)).mul (cP s)).add (((cC s).pow b).mul (cP' s)))
  -- the locally uniform bounds
  obtain ⟨cφ0, Cφ, C1, hcφ, -, hφb⟩ := SpAux.phi_bounds Wt
  obtain ⟨c, Kc, hc, hKc, hCb⟩ := SpAux.Cs_bounds B
  obtain ⟨K1, hK10, hK1⟩ := B.Cs_time_le
  have hsib : B.Sibling B := ⟨rfl, rfl⟩
  set T := 2 * s
  set H0 : ℝ → Vel 3 × Vel 3 → ℝ := fun τ z ↦
    bracket z.1 ^ (η + 2 * (a : ℝ)) * pdXV α β (g τ) z.1 z.2 ^ 2 with hH0
  set H1 : ℝ → Vel 3 × Vel 3 → ℝ := fun τ z ↦ bracket z.1 ^ (η + 2 * (a : ℝ)) * P' τ z ^ 2
    with hH1
  have cJ : Continuous fun z : Vel 3 × Vel 3 ↦ bracket z.1 ^ (η + 2 * (a : ℝ)) :=
    (continuous_bracket.rpow_const fun X ↦ Or.inl (bracket_pos X).ne').comp continuous_fst
  set S0 := fun z ↦ ⨆ τ ∈ Icc (-T) T, ENNReal.ofReal (H0 τ z) with hS0
  set S1 := fun z ↦ ⨆ τ ∈ Icc (-T) T, ENNReal.ofReal (H1 τ z) with hS1
  have mS0 : Measurable S0 :=
    measurable_biSup_ofReal (fun τ ↦ cJ.mul ((cP τ).pow 2)) _
  have mS1 : Measurable S1 :=
    measurable_biSup_ofReal (fun τ ↦ cJ.mul ((cP' τ).pow 2)) _
  have fin0 : ∫⁻ z, S0 z ≠ ⊤ := by
    have h := hg.2 T α β 0 0
    simp only [pow_zero, mul_one, iteratedDeriv_zero] at h
    rw [Measure.volume_eq_prod, lintegral_prod _ mS0.aemeasurable]
    exact h.ne
  have fin1 : ∫⁻ z, S1 z ≠ ⊤ := by
    have h := hg.2 T α β 0 1
    simp only [pow_zero, mul_one, iteratedDeriv_one] at h
    simp_rw [show ∀ τ X V, deriv (fun τ ↦ pdXV α β (g τ) X V) τ = P' τ (X, V) from
      fun τ X V ↦ (hdP τ (X, V)).deriv] at h
    rw [Measure.volume_eq_prod, lintegral_prod _ mS1.aemeasurable]
    exact h.ne
  set D := 2 * Cφ ^ (2 * a) * Kc ^ (2 * b) * (b ^ 2 * K1 ^ 2 + 1)
  set A : Vel 3 × Vel 3 → ℝ := fun z ↦ D * ((S0 z).toReal + (S1 z).toReal)
  have hA : Integrable A :=
    ((integrable_toReal_of_lintegral_ne_top mS0.aemeasurable fin0).add
      (integrable_toReal_of_lintegral_ne_top mS1.aemeasurable fin1)).const_mul D
  have hK : 0 ≤ Cφ ^ (2 * a) * Kc ^ (2 * b) :=
    mul_nonneg (Even.pow_nonneg (even_two_mul a) Cφ) (pow_nonneg hKc.le _)
  have hε : 0 < s / 2 := by positivity
  have hb : ∀ᵐ z ∂(volume : Measure (Vel 3 × Vel 3)), ∀ τ ∈ ball s (s / 2),
      w z * F τ z ^ 2 ≤ A z ∧ w z * F' τ z ^ 2 ≤ A z := by
    filter_upwards [ae_lt_top' mS0.aemeasurable fin0, ae_lt_top' mS1.aemeasurable fin1]
      with z h0 h1 τ hτ
    rw [mem_ball, Real.dist_eq, abs_lt] at hτ
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have hτT : τ ∈ Icc (-T) T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have e0 : H0 τ z ≤ (S0 z).toReal := le_toReal_biSup (f := fun τ ↦ H0 τ z) h0.ne hτT
    have e1 : H1 τ z ≤ (S1 z).toReal := le_toReal_biSup (f := fun τ ↦ H1 τ z) h1.ne hτT
    have s0 : 0 ≤ (S0 z).toReal := ENNReal.toReal_nonneg
    have s1 : 0 ≤ (S1 z).toReal := ENNReal.toReal_nonneg
    have hJ : 0 < bracket z.1 := bracket_pos _
    obtain ⟨hφl, hφu, -⟩ := hφb z.1
    have hφ0 : 0 ≤ Wt.φ z.1 := le_trans (by positivity) hφl
    have hC0 := B.Cs_pos τ z.1
    have hCK : B.Cs τ z.1 ≤ Kc := (hCb B hsib τ z.1).2 hτ0.le
    have hC'b := hK1 τ hτ0.le z.1
    have hJφ : bracket z.1 ^ η * Wt.φ z.1 ^ (2 * a) ≤ Cφ ^ (2 * a) * bracket z.1 ^ (η + 2 * (a : ℝ))
        := hasDerivAt_YNormSq_Dab_full_hJφ Wt η a hJ hφu hφ0
    have hCb2 : B.Cs τ z.1 ^ (2 * b) ≤ Kc ^ (2 * b) := pow_le_pow_left₀ hC0.le hCK _
    have hu : (b * B.Cs τ z.1 ^ (b - 1) * C' τ z.1) ^ 2 ≤ b ^ 2 * K1 ^ 2 * Kc ^ (2 * b) :=
      sq_mul_pow_sub_one_mul_le b hC0 hCK hK10 hC'b
    set p := pdXV α β (g τ) z.1 z.2
    set q := P' τ z
    set u := (b : ℝ) * B.Cs τ z.1 ^ (b - 1) * C' τ z.1
    have hH0 : H0 τ z = bracket z.1 ^ (η + 2 * (a : ℝ)) * p ^ 2 := rfl
    have hH1 : H1 τ z = bracket z.1 ^ (η + 2 * (a : ℝ)) * q ^ 2 := rfl
    have hJa : 0 ≤ bracket z.1 ^ (η + 2 * (a : ℝ)) := by positivity
    have hKb : 0 ≤ (b : ℝ) ^ 2 * K1 ^ 2 := by positivity
    have hDsplit : D * ((S0 z).toReal + (S1 z).toReal) =
        2 * (Cφ ^ (2 * a) * Kc ^ (2 * b)) * ((S0 z).toReal + (S1 z).toReal) +
          2 * (Cφ ^ (2 * a) * Kc ^ (2 * b)) * ((b : ℝ) ^ 2 * K1 ^ 2) *
            ((S0 z).toReal + (S1 z).toReal) := by ring
    have hx : 0 ≤ 2 * (Cφ ^ (2 * a) * Kc ^ (2 * b)) * ((b : ℝ) ^ 2 * K1 ^ 2) *
        ((S0 z).toReal + (S1 z).toReal) := by positivity
    constructor
    · have hwF : w z * F τ z ^ 2 =
          (bracket z.1 ^ η * Wt.φ z.1 ^ (2 * a)) * B.Cs τ z.1 ^ (2 * b) * p ^ 2 := by
        simp only [hw, hF, Dab, p]; ring
      have : w z * F τ z ^ 2 ≤ Cφ ^ (2 * a) * Kc ^ (2 * b) * (S0 z).toReal := by
        rw [hwF]
        calc _ ≤ (Cφ ^ (2 * a) * bracket z.1 ^ (η + 2 * (a : ℝ))) * Kc ^ (2 * b) * p ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul hJφ hCb2 (by positivity)
                (mul_nonneg (Even.pow_nonneg (even_two_mul a) Cφ) hJa)) (sq_nonneg _)
          _ = Cφ ^ (2 * a) * Kc ^ (2 * b) * H0 τ z := by rw [hH0]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e0 hK
      change _ ≤ D * ((S0 z).toReal + (S1 z).toReal)
      have f0 : 0 ≤ Cφ ^ (2 * a) * Kc ^ (2 * b) * (S0 z).toReal := mul_nonneg hK s0
      have f1 : 0 ≤ Cφ ^ (2 * a) * Kc ^ (2 * b) * (S1 z).toReal := mul_nonneg hK s1
      have e : 2 * (Cφ ^ (2 * a) * Kc ^ (2 * b)) * ((S0 z).toReal + (S1 z).toReal) =
          2 * (Cφ ^ (2 * a) * Kc ^ (2 * b) * (S0 z).toReal) +
            2 * (Cφ ^ (2 * a) * Kc ^ (2 * b) * (S1 z).toReal) := by ring
      rw [hDsplit, e]; linarith
    · have hwF : w z * F' τ z ^ 2 =
          (bracket z.1 ^ η * Wt.φ z.1 ^ (2 * a)) * (u * p + B.Cs τ z.1 ^ b * q) ^ 2 := by
        simp only [hw, hF', p, q, u]; ring
      have hsq : (u * p + B.Cs τ z.1 ^ b * q) ^ 2 ≤
          2 * ((b : ℝ) ^ 2 * K1 ^ 2 * Kc ^ (2 * b)) * p ^ 2 + 2 * Kc ^ (2 * b) * q ^ 2 :=
        sq_mul_add_mul_le hu ((pow_mul' _ 2 b).symm.trans_le hCb2)
      have : w z * F' τ z ^ 2 ≤ 2 * (Cφ ^ (2 * a) * Kc ^ (2 * b)) *
          ((b : ℝ) ^ 2 * K1 ^ 2 * (S0 z).toReal + (S1 z).toReal) := by
        rw [hwF]
        calc _ ≤ (Cφ ^ (2 * a) * bracket z.1 ^ (η + 2 * (a : ℝ))) *
              (2 * ((b : ℝ) ^ 2 * K1 ^ 2 * Kc ^ (2 * b)) * p ^ 2 + 2 * Kc ^ (2 * b) * q ^ 2) :=
              mul_le_mul hJφ hsq (sq_nonneg _) (mul_nonneg
                (Even.pow_nonneg (even_two_mul a) Cφ) hJa)
          _ = 2 * (Cφ ^ (2 * a) * Kc ^ (2 * b)) * ((b : ℝ) ^ 2 * K1 ^ 2 * H0 τ z + H1 τ z) := by
              rw [hH0, hH1]; ring
          _ ≤ _ := by gcongr
      change _ ≤ D * ((S0 z).toReal + (S1 z).toReal)
      have f0 : 0 ≤ Cφ ^ (2 * a) * Kc ^ (2 * b) * (S0 z).toReal := mul_nonneg hK s0
      have f1 : 0 ≤ Cφ ^ (2 * a) * Kc ^ (2 * b) * ((b : ℝ) ^ 2 * K1 ^ 2) * (S1 z).toReal :=
        mul_nonneg (mul_nonneg hK hKb) s1
      have e : D * ((S0 z).toReal + (S1 z).toReal) -
          2 * (Cφ ^ (2 * a) * Kc ^ (2 * b)) *
            ((b : ℝ) ^ 2 * K1 ^ 2 * (S0 z).toReal + (S1 z).toReal) =
          2 * (Cφ ^ (2 * a) * Kc ^ (2 * b) * (S0 z).toReal) +
            2 * (Cφ ^ (2 * a) * Kc ^ (2 * b) * ((b : ℝ) ^ 2 * K1 ^ 2) * (S1 z).toReal) := by
        ring
      linarith
  have hm : ∀ τ ∈ ball s (s / 2), AEStronglyMeasurable (fun z ↦ w z * F τ z ^ 2) :=
    fun τ _ ↦ (cw.mul ((cF τ).pow 2)).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun z ↦ w z * (2 * F s z * F' s z)) :=
    (cw.mul ((continuous_const.mul (cF s)).mul cF')).aestronglyMeasurable
  obtain ⟨hI, hD⟩ := hasDerivAt_integral_weighted_sq (μ := volume) (w := w)
    (fun z ↦ Real.rpow_nonneg (bracket_pos _).le _) hε hA hm hm' (fun z τ _ ↦ hd z τ) hb
  have hint : ∀ τ ∈ ball s (s / 2), Integrable (fun z ↦ w z * F τ z ^ 2) := by
    intro τ hτ
    refine hA.mono' (hm τ hτ) (hb.mono fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _)
      (sq_nonneg _))]
    exact (hz τ hτ).1
  have hder : ∀ z : Vel 3 × Vel 3, deriv (fun τ ↦ F τ z) s = F' s z := fun z ↦ (hd z s).deriv
  refine ⟨cF'.congr fun z ↦ (hder z).symm, ?_, (hD.congr_of_eventuallyEq ?_).congr_deriv ?_⟩
  · rw [← Measure.volume_eq_prod]
    refine hI.congr (Eventually.of_forall fun z ↦ ?_)
    change w z * (2 * F s z * F' s z) = _
    rw [← hder z]
  · filter_upwards [ball_mem_nhds s hε] with τ hτ
    have hτ0 : 0 < τ := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hτ; linarith [hτ.1]
    rw [← integral_integral_sq_eq (B.isPhaseRegular_Dab Wt (hg.isPhaseRegular τ) hτ0.le α β)]
    have h := integral_prod _ (hint τ hτ)
    rw [← Measure.volume_eq_prod] at h
    exact h.symm
  · have h := integral_prod _ hI
    rw [← Measure.volume_eq_prod] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    change w (X, V) * (2 * F s (X, V) * F' s (X, V)) =
      bracket X ^ η * (2 * B.Dab Wt s α β (g s) X V * deriv (fun τ ↦ F τ (X, V)) s)
    rw [(hd (X, V) s).deriv]

end Background

end KineticTheory.Implosion

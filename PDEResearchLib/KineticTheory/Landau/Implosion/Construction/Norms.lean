import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.DerivAux
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Prop95.EtaBar.BarForcing
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.RegularFM
import PDEResearchLib.KineticTheory.Implosion.Spaces.MacroPointwise
import PDEResearchLib.KineticTheory.Landau.Implosion.LocalExistence.Comparison

/-!
# Construction (BCGJVY §9.3): norms of the initial datum

Elementary properties of the background; the weighted norms of `F_{m,pos}` ((9.18),
`FmPos_normSq_le`); elementary inequalities for the positivity of the initial datum; pointwise
bounds (`macro_pointwise_le`), sums and finiteness of the norms (auxiliary).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow norm_le_bracket one_le_bracket)

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open FluidEquations.CompressibleEuler.Implosion

/-! ### Elementary properties of the background -/

/-- `Ū(X) → 0` as `|X| → ∞`. -/
theorem Ubar_tendsto_zero (B' : Background) :
    Tendsto B'.Ubar (cocompact (Vel 3)) (𝓝 0) := by
  obtain ⟨K, hK⟩ := B'.P.vel_decay 0
  have hr := B'.P.one_lt_r
  have h1 : Tendsto (fun X : Vel 3 => ‖X‖ ^ (-(B'.P.r - 1))) (cocompact (Vel 3)) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_norm_cocompact_atTop
  have h1' : Tendsto (fun X : Vel 3 => K * ‖X‖ ^ (-(B'.P.r - 1))) (cocompact (Vel 3)) (𝓝 0) := by
    have := h1.const_mul K; rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ h1'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with X hX
  have h2 := hK X
  rw [norm_iteratedFDeriv_zero] at h2
  have hK0 : 0 ≤ K := by
    by_contra hneg
    have : K * bracket X ^ (-B'.P.r + 1 - ((0 : ℕ) : ℝ)) < 0 :=
      mul_neg_of_neg_of_pos (not_le.mp hneg) (Real.rpow_pos_of_pos (bracket_pos X) _)
    linarith [norm_nonneg (velField B'.P.U X)]
  have h3 : bracket X ^ (-B'.P.r + 1 - ((0 : ℕ) : ℝ)) ≤ ‖X‖ ^ (-(B'.P.r - 1)) := by
    rw [show -B'.P.r + 1 - ((0 : ℕ) : ℝ) = -(B'.P.r - 1) by push_cast; ring]
    exact Real.rpow_le_rpow_of_nonpos hX (norm_le_bracket X) (by linarith)
  calc ‖B'.Ubar X‖ = ‖velField B'.P.U X‖ := rfl
    _ ≤ K * bracket X ^ (-B'.P.r + 1 - ((0 : ℕ) : ℝ)) := h2
    _ ≤ K * ‖X‖ ^ (-(B'.P.r - 1)) := mul_le_mul_of_nonneg_left h3 hK0

/-- `C̄_s = R_s^{−r+1}` for `|X| ≥ 2R_s`. -/
theorem Cs_far (B' : Background) (s : ℝ) (X : Vel 3) (hX : 2 * B'.Rs s ≤ ‖X‖) :
    B'.Cs s X = B'.Rs s ^ (-B'.r + 1) := by
  have hR := B'.Rs_pos s
  have h : B'.χ ((B'.Rs s)⁻¹ • X) = 0 := B'.χ_eq_zero _ (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [le_inv_mul_iff₀ hR]; linarith)
  simp [Background.Cs, h]

/-- Continuous functions vanishing outside a ball are bounded. -/
theorem bounded_of_vanish {E : Type*} [NormedAddCommGroup E] {W : Vel 3 → E} (hW : Continuous W)
    {R : ℝ} (hR : ∀ X : Vel 3, R ≤ ‖X‖ → W X = 0) : ∃ K, 0 ≤ K ∧ ∀ X, ‖W X‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Vel 3) (max R 0)).exists_bound_of_continuousOn
    hW.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun X => ?_⟩
  by_cases hX : ‖X‖ ≤ max R 0
  · exact (hK X (by simpa using hX)).trans (le_max_left _ _)
  · rw [hR X ((le_max_left R 0).trans (not_le.mp hX).le), norm_zero]
    exact le_max_right _ _

/-- `(fun w : Vel 3 × ℝ × ℝ => Background.fmCoef w i)` is smooth. -/
theorem contDiff_fmCoef (i : Fin 5) :
    ContDiff ℝ ∞ (fun w : Vel 3 × ℝ × ℝ => Background.fmCoef w i) := by
  have hU : ∀ j : Fin 3, ContDiff ℝ ∞ (fun w : Vel 3 × ℝ × ℝ => w.1 j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j : Vel 3 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hP : ContDiff ℝ ∞ (fun w : Vel 3 × ℝ × ℝ => w.2.1) := contDiff_fst.comp contDiff_snd
  have hB : ContDiff ℝ ∞ (fun w : Vel 3 × ℝ × ℝ => w.2.2) := contDiff_snd.comp contDiff_snd
  fin_cases i
  · exact hP.add hB
  · exact contDiff_const.mul (hU 0)
  · exact contDiff_const.mul (hU 1)
  · exact contDiff_const.mul (hU 2)
  · exact ((contDiff_const.mul hP).sub (contDiff_const.mul hB)).div_const _

/-- If `f` is a Schwartz function, then `f` is smooth. -/
theorem contDiff_of_isSchwartzFn {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) : ContDiff ℝ ∞ f := by
  obtain ⟨φ, rfl⟩ := hf; exact φ.smooth ⊤

/-- `F_M(W)` is jointly smooth for smooth `W`. -/
theorem contDiff_FM (B' : Background) (s : ℝ) {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B'.FM s W p.1 p.2) := by
  have hb : ∀ i, ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B'.basis i s p.1 p.2) := fun i => by
    have h := (((Background.SpAux.contDiff_Cs B' s).comp contDiff_fst).rpow_const_of_ne
      (p := -(3 / 2 : ℝ)) fun p : Vel 3 × Vel 3 => (B'.Cs_pos s p.1).ne').mul
      ((contDiff_of_isSchwartzFn (Implosion.isSchwartzFn_refBasis_lb i)).comp
        (Background.SpAux.contDiff_Vring B' s))
    have e : (fun p : Vel 3 × Vel 3 => B'.basis i s p.1 p.2) = fun p =>
        B'.Cs s p.1 ^ (-(3 / 2 : ℝ)) * (refBasis i ∘ fun p : Vel 3 × Vel 3 =>
          B'.Vring s p.1 p.2) p := by
      funext p; rw [Implosion.SymCalcT.basis_eq_rpow]; rfl
    rw [e]; exact h
  have h := ContDiff.sum (s := Finset.univ) fun i _ =>
    ((contDiff_fmCoef i).comp (hW.comp contDiff_fst)).mul (hb i)
  have e : (fun p : Vel 3 × Vel 3 => B'.FM s W p.1 p.2) = fun p =>
      ∑ i ∈ Finset.univ, ((fun w => Background.fmCoef w i) ∘ (W ∘ Prod.fst)) p *
        B'.basis i s p.1 p.2 := by
    funext p; rw [Background.FM_eq_sum]; rfl
  rw [e]; exact h

/-- `F_{m,pos}` is jointly smooth. -/
theorem contDiff_FmPos (B' : Background) (l : ℝ) :
    ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => FmPos B' l p.1 p.2) := by
  have h := (((contDiff_bracket_rpow (-l)).comp contDiff_fst).mul
    (((Background.SpAux.contDiff_Cs B' 0).comp contDiff_fst).rpow_const_of_ne
      (p := -(3 / 2 : ℝ)) fun p : Vel 3 × Vel 3 => (B'.Cs_pos 0 p.1).ne')).mul
    ((contDiff_of_isSchwartzFn isSchwartzFn_Gpos).comp (Background.SpAux.contDiff_Vring B' 0))
  have e : (fun p : Vel 3 × Vel 3 => FmPos B' l p.1 p.2) = fun p =>
      ((fun v => bracket v ^ (-l)) ∘ Prod.fst) p * B'.Cs 0 p.1 ^ (-(3 / 2 : ℝ)) *
        (Gpos ∘ fun p : Vel 3 × Vel 3 => B'.Vring 0 p.1 p.2) p := by
    funext p; rw [FmPos_eq]; rfl
  rw [e]; exact h

/-! ### Weighted norms of `F_{m,pos}` -/

/-- `gauss c w ^ 2` equals `gauss (2 * c) w`. -/
theorem gauss_sq (c : ℝ) (w : Vel 3) : gauss c w ^ 2 = gauss (2 * c) w := by
  unfold gauss; rw [sq, ← Real.exp_add]; ring_nf

/-- `gauss c w` is nonnegative. -/
theorem gauss_nonneg (c : ℝ) (w : Vel 3) : 0 ≤ gauss c w := (Real.exp_pos _).le

/-- **The derivatives of `F_{m,pos}`**: `|∂^α_X ∂^β_V F_{m,pos}| ≲_{α,β}
⟨X⟩^{−l−|α|} C̄_0^{−3/2−|β|} e^{−|V̊|²/10}`, uniformly over siblings. (Each `∂_X` costs `⟨X⟩^{−1}`
on `⟨X⟩^{−l}`, `C̄_0^{−3/2}` and `G(V̊)` since `|∇ᵏC̄_0| ≲ ⟨X⟩^{−k}C̄_0` (Lemma 3.2),
`|∇ᵏŪ| ≲ ⟨X⟩^{−k}C̄_0` ((3.1a) and `C̄_0 ≳ ⟨X⟩^{1−r}`); each `∂_V` costs `C̄_0^{−1}`; and
`G = P_m^µ µ^{1/4}` has derivatives `≲ e^{−5|w|²/48}`, which absorb the polynomial factors
`(1 + |V̊|)^{|α|}`.) -/
theorem FmPos_pdXV_le (B : Background) (l : ℝ) (α β : MI) :
    ∃ K : ℝ, ∀ B', B.Sibling B' → ∀ X V, |pdXV α β (FmPos B' l) X V| ≤
      K * bracket X ^ (-l - α.abs) * B'.Cs 0 X ^ (-(3 / 2 : ℝ) - β.abs) *
        gauss (1 / 10) (B'.Vring 0 X V) := by
  obtain ⟨K₁, K₂, hK⟩ := FmPos_resc_le B l (α.abs + β.abs)
  obtain ⟨C, hC0, hC⟩ := bracket_pow_mul_gauss_le (2 * α.abs + β.abs + 2)
  set cq : ℝ := ((2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2)) ^ (1 / 4 : ℝ) with hcq
  have hcq0 : 0 ≤ cq := by positivity
  refine ⟨(|K₁| + |K₂|) * cq * C, fun B' hB' X V => ?_⟩
  set J := bracket X with hJ
  set c₀ := B'.Cs 0 X with hc₀
  set w₀ := B'.Vring 0 X V with hw₀
  set jw := bracket w₀ with hjw
  have hJ0 : 0 < J := bracket_pos X
  have hc0 : 0 < c₀ := B'.Cs_pos 0 X
  have hjw1 : 1 ≤ jw := one_le_bracket w₀
  have hjw0 : 0 < jw := by linarith
  set a := J * jw⁻¹ ^ 2
  set b := c₀ * jw⁻¹
  have h1 := PhaseCalc.abs_scaled_pdXV_le (contDiff_FmPos B' l) α β X V a b
  have h2 := hK B' hB' X V
  have h3 := h1.trans h2
  -- `µ^{1/2} ≤ µ^{1/4} = c_q e^{−5|w₀|²/24}`
  have hmu0 : 0 ≤ mu w₀ := (Implosion.mu_pos_lb w₀).le
  have hmu4 : mu w₀ ^ (1 / 4 : ℝ) = cq * gauss (5 / 24) w₀ := mu_rpow_quarter w₀
  have hmu2 : mu w₀ ^ (1 / 2 : ℝ) ≤ mu w₀ ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (Implosion.mu_pos_lb w₀) (lwp_mu_le_one w₀) (by norm_num)
  have hm4 : 0 ≤ mu w₀ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hmu0 _
  have hJl : 0 ≤ J ^ (-l) * c₀ ^ (-(3 / 2 : ℝ)) := by positivity
  have h4 : mu w₀ ^ (1 / 4 : ℝ) * K₁ + jw ^ 2 * mu w₀ ^ (1 / 2 : ℝ) * K₂ ≤
      (|K₁| + |K₂|) * cq * (jw ^ 2 * gauss (5 / 24) w₀) := by
    have hg := gauss_nonneg (5 / 24) w₀
    have e1 : mu w₀ ^ (1 / 4 : ℝ) * K₁ ≤ jw ^ 2 * mu w₀ ^ (1 / 4 : ℝ) * |K₁| := by
      have : 1 ≤ jw ^ 2 := one_le_pow₀ hjw1
      calc mu w₀ ^ (1 / 4 : ℝ) * K₁ ≤ mu w₀ ^ (1 / 4 : ℝ) * |K₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hm4
        _ ≤ jw ^ 2 * mu w₀ ^ (1 / 4 : ℝ) * |K₁| := by
            rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) this
    have e2 : jw ^ 2 * mu w₀ ^ (1 / 2 : ℝ) * K₂ ≤ jw ^ 2 * mu w₀ ^ (1 / 4 : ℝ) * |K₂| := by
      calc jw ^ 2 * mu w₀ ^ (1 / 2 : ℝ) * K₂ ≤ jw ^ 2 * mu w₀ ^ (1 / 2 : ℝ) * |K₂| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ jw ^ 2 * mu w₀ ^ (1 / 4 : ℝ) * |K₂| := by gcongr
    calc _ ≤ jw ^ 2 * mu w₀ ^ (1 / 4 : ℝ) * |K₁| + jw ^ 2 * mu w₀ ^ (1 / 4 : ℝ) * |K₂| :=
          add_le_add e1 e2
      _ = _ := by rw [hmu4]; ring
  -- undo the scaling
  have hab : a ^ α.abs * b ^ β.abs = J ^ α.abs * c₀ ^ β.abs * (jw ^ (2 * α.abs + β.abs))⁻¹ := by
    simp only [a, b, mul_pow, inv_pow, ← pow_mul, pow_add]; ring
  have hab0 : 0 < a ^ α.abs * b ^ β.abs := by positivity
  rw [abs_mul, abs_of_pos hab0] at h3
  have h5 : |pdXV α β (FmPos B' l) X V| ≤ (a ^ α.abs * b ^ β.abs)⁻¹ *
      (J ^ (-l) * c₀ ^ (-(3 / 2 : ℝ)) * ((|K₁| + |K₂|) * cq * (jw ^ 2 * gauss (5 / 24) w₀))) := by
    rw [le_inv_mul_iff₀ hab0]
    exact h3.trans (mul_le_mul_of_nonneg_left h4 hJl)
  have e3 : (a ^ α.abs * b ^ β.abs)⁻¹ * (J ^ (-l) * c₀ ^ (-(3 / 2 : ℝ))) =
      J ^ (-l - α.abs) * c₀ ^ (-(3 / 2 : ℝ) - β.abs) * jw ^ (2 * α.abs + β.abs) := by
    rw [hab, Real.rpow_sub hJ0, Real.rpow_sub hc0, Real.rpow_natCast, Real.rpow_natCast]
    field_simp
  have h6 : jw ^ (2 * α.abs + β.abs) * (jw ^ 2 * gauss (5 / 24) w₀) ≤ C * gauss (1 / 10) w₀ := by
    rw [← mul_assoc, ← pow_add]; exact hC w₀
  have hP : 0 ≤ J ^ (-l - α.abs) * c₀ ^ (-(3 / 2 : ℝ) - β.abs) := by positivity
  calc |pdXV α β (FmPos B' l) X V| ≤ _ := h5
    _ = (|K₁| + |K₂|) * cq * (J ^ (-l - α.abs) * c₀ ^ (-(3 / 2 : ℝ) - β.abs)) *
          (jw ^ (2 * α.abs + β.abs) * (jw ^ 2 * gauss (5 / 24) w₀)) := by
        rw [← mul_assoc, e3]; ring
    _ ≤ (|K₁| + |K₂|) * cq * (J ^ (-l - α.abs) * c₀ ^ (-(3 / 2 : ℝ) - β.abs)) *
          (C * gauss (1 / 10) w₀) := by gcongr
    _ = _ := by ring

/-- **The weighted derivatives of `F_{m,pos}`**: `|D_{α,β} F_{m,pos}| ≲_{α,β} ⟨X⟩^{−l}C̄_0^{−3/2}
e^{−|V̊|²/10}`, uniformly over siblings (from `FmPos_pdXV_le` and `φ₁ ≲ ⟨X⟩`). -/
theorem FmPos_Dab_le (B : Background) (Wt : SpatialWeight) (l : ℝ) (α β : MI) :
    ∃ K : ℝ, ∀ B', B.Sibling B' → ∀ X V, |B'.Dab Wt 0 α β (FmPos B' l) X V| ≤
      K * bracket X ^ (-l) * B'.Cs 0 X ^ (-(3 / 2 : ℝ)) * gauss (1 / 10) (B'.Vring 0 X V) := by
  obtain ⟨K, hK⟩ := FmPos_pdXV_le B l α β
  obtain ⟨cφ, Cφ, hcφ, hφ⟩ := Wt.comparable
  refine ⟨Cφ ^ α.abs * K, fun B' hB X V => ?_⟩
  have hj := bracket_pos X
  have hC := B'.Cs_pos 0 X
  have hg := gauss_nonneg (1 / 10) (B'.Vring 0 X V)
  have hφ0 : 0 ≤ Wt.φ X := le_trans (mul_nonneg hcφ.le hj.le) (hφ X).1
  have hCφ : 0 ≤ Cφ := by
    by_contra h
    have := (hφ X).2
    nlinarith [mul_pos hcφ hj, (hφ X).1]
  have h1 := hK B' hB X V
  have hK0 : 0 ≤ K * bracket X ^ (-l - α.abs) * B'.Cs 0 X ^ (-(3 / 2 : ℝ) - β.abs) *
      gauss (1 / 10) (B'.Vring 0 X V) := (abs_nonneg _).trans h1
  have e1 : bracket X ^ α.abs * bracket X ^ (-l - α.abs) = bracket X ^ (-l) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hj]; congr 1; ring
  have e2 : B'.Cs 0 X ^ β.abs * B'.Cs 0 X ^ (-(3 / 2 : ℝ) - β.abs) =
      B'.Cs 0 X ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hC]; congr 1; ring
  unfold Background.Dab
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hφ0 _), abs_of_nonneg (pow_nonneg hC.le _)]
  calc Wt.φ X ^ α.abs * B'.Cs 0 X ^ β.abs * |pdXV α β (FmPos B' l) X V|
      ≤ (Cφ * bracket X) ^ α.abs * B'.Cs 0 X ^ β.abs * (K * bracket X ^ (-l - α.abs) *
          B'.Cs 0 X ^ (-(3 / 2 : ℝ) - β.abs) * gauss (1 / 10) (B'.Vring 0 X V)) := by
        gcongr
        exact (hφ X).2
    _ = Cφ ^ α.abs * K * (bracket X ^ α.abs * bracket X ^ (-l - α.abs)) *
          (B'.Cs 0 X ^ β.abs * B'.Cs 0 X ^ (-(3 / 2 : ℝ) - β.abs)) *
            gauss (1 / 10) (B'.Vring 0 X V) := by ring
    _ = _ := by rw [e1, e2]

/-- `∫ h(V̊) dV = C̄_s³ ∫ h` for lower integrals of nonnegative Schwartz `h`. -/
theorem lintegral_comp_Vring (B' : Background) (s : ℝ) (X : Vel 3) {h : Vel 3 → ℝ}
    (hh : IsSchwartzFn h) (hnn : ∀ w, 0 ≤ h w) :
    ∫⁻ V, ENNReal.ofReal (h (B'.Vring s X V)) = ENNReal.ofReal (B'.Cs s X ^ 3 * ∫ w, h w) := by
  obtain ⟨φ, hφ⟩ := isSchwartzFn_comp_Vring B' s X hh
  have hi : Integrable (fun V => h (B'.Vring s X V)) := by rw [← hφ]; exact φ.integrable
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun V => hnn _),
    integral_comp_Vring]

/-- `⟨X⟩^q ∈ L¹(ℝ³)` for `q < −3`. -/
theorem integrable_bracket_rpow {q : ℝ} (hq : q < -3) : Integrable (fun X : Vel 3 =>
    bracket X ^ q) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Vel 3) (μ := volume) (r := -q)
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  refine h.congr (Eventually.of_forall fun X => ?_)
  simp only
  rw [bracket, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- `‖D_{α,β}F_{m,pos}‖²_{Y_{η}} ≤ K² (∫ e^{−|w|²/5}) ∫ ⟨X⟩^{η−2l}`. -/
theorem YNormSq_Dab_FmPos_le (B' : Background) (Wt : SpatialWeight) (l η : ℝ) (α β : MI)
    (K : ℝ) (hK : ∀ X V, |B'.Dab Wt 0 α β (FmPos B' l) X V| ≤
      K * bracket X ^ (-l) * B'.Cs 0 X ^ (-(3 / 2 : ℝ)) * gauss (1 / 10) (B'.Vring 0 X V))
    (hint : Integrable (fun X : Vel 3 => bracket X ^ (η - 2 * l))) :
    YNormSq η (B'.Dab Wt 0 α β (FmPos B' l)) ≤
      ENNReal.ofReal (K ^ 2 * (∫ w, gauss (1 / 5) w) * ∫ X : Vel 3, bracket X ^ (η - 2 * l)) := by
  have hgS : IsSchwartzFn (gauss (1 / 5)) := isSchwartzFn_gauss (by norm_num)
  have hIG : 0 ≤ ∫ w, gauss (1 / 5) w := integral_nonneg fun w => gauss_nonneg _ _
  have hV : ∀ X, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt 0 α β (FmPos B' l) X V ^ 2) ≤
      ENNReal.ofReal (K ^ 2 * (∫ w, gauss (1 / 5) w) * bracket X ^ (-2 * l)) := by
    intro X
    have hC := B'.Cs_pos 0 X
    have hj := bracket_pos X
    have hpt : ∀ V, B'.Dab Wt 0 α β (FmPos B' l) X V ^ 2 ≤
        K ^ 2 * bracket X ^ (-2 * l) * (B'.Cs 0 X ^ 3)⁻¹ * gauss (1 / 5) (B'.Vring 0 X V) := by
      intro V
      have h1 := hK X V
      have h0 : 0 ≤ K * bracket X ^ (-l) * B'.Cs 0 X ^ (-(3 / 2 : ℝ)) *
          gauss (1 / 10) (B'.Vring 0 X V) := (abs_nonneg _).trans h1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      refine h2.trans (le_of_eq ?_)
      have e1 : (bracket X ^ (-l)) ^ 2 = bracket X ^ (-2 * l) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; congr 1; push_cast; ring
      have e2 : (B'.Cs 0 X ^ (-(3 / 2 : ℝ))) ^ 2 = (B'.Cs 0 X ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le, ← Real.rpow_natCast,
          ← Real.rpow_neg hC.le]; norm_num
      rw [mul_pow, mul_pow, mul_pow, e1, e2, gauss_sq]
      norm_num
    calc ∫⁻ V, ENNReal.ofReal (B'.Dab Wt 0 α β (FmPos B' l) X V ^ 2)
        ≤ ∫⁻ V, ENNReal.ofReal (K ^ 2 * bracket X ^ (-2 * l) * (B'.Cs 0 X ^ 3)⁻¹) *
            ENNReal.ofReal (gauss (1 / 5) (B'.Vring 0 X V)) := by
          refine lintegral_mono fun V => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt V)
      _ = ENNReal.ofReal (K ^ 2 * bracket X ^ (-2 * l) * (B'.Cs 0 X ^ 3)⁻¹) *
            ENNReal.ofReal (B'.Cs 0 X ^ 3 * ∫ w, gauss (1 / 5) w) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_comp_Vring B' 0 X hgS (gauss_nonneg _)]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  unfold YNormSq
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt 0 α β (FmPos B' l) X V ^ 2)
      ≤ ∫⁻ X, ENNReal.ofReal (K ^ 2 * (∫ w, gauss (1 / 5) w) * bracket X ^ (η - 2 * l)) := by
        refine lintegral_mono fun X => ?_
        have hj := bracket_pos X
        refine (mul_le_mul_right (hV X) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hj.le _)]
        congr 1
        rw [show η - 2 * l = η + -2 * l by ring, Real.rpow_add hj]; ring
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (Eventually.of_forall fun X => by
            have := Real.rpow_nonneg (bracket_pos X).le (η - 2 * l); positivity),
          integral_const_mul]

/-- `F_{m,pos} ∈ ⋂ₙ Yⁿ_{η̄}` with all velocity moments (`l > 3(r − 1)` makes `⟨X⟩^{η̄−2l}`
integrable, as `C̄_s^{−3} ≲ ⟨X⟩^{3(r−1)}`). -/
theorem FmPos_regular (B' : Background) {l : ℝ} (hl : 3 * (B'.r - 1) < l) :
    IsPhaseRegular (etaBar B'.r) (FmPos B' l) := by
  refine ⟨contDiff_FmPos B' l, fun α β m => ?_⟩
  obtain ⟨K, hK⟩ := FmPos_pdXV_le B' l α β
  have hr := B'.P.one_lt_r
  -- bounds on `C̄_0` and `Ū` for this background
  obtain ⟨cC, CC, hcC, hcomp⟩ := B'.Cs_comparable
  have hRs0 := B'.Rs_pos 0
  set c₀ := cC * B'.Rs 0 ^ (-B'.r + 1) with hc₀
  set C₀ := CC * (1 + B'.Rs 0 ^ (-B'.r + 1)) with hC₀
  have hc₀pos : 0 < c₀ := mul_pos hcC (Real.rpow_pos_of_pos hRs0 _)
  have hCs : ∀ X, c₀ ≤ B'.Cs 0 X ∧ B'.Cs 0 X ≤ C₀ := fun X => by
    have h : cC * (bracket X ^ (-B'.r + 1) + B'.Rs 0 ^ (-B'.r + 1)) ≤ B'.Cs 0 X ∧
        B'.Cs 0 X ≤ CC * (bracket X ^ (-B'.r + 1) + B'.Rs 0 ^ (-B'.r + 1)) :=
      hcomp B'.R0 B'.one_le_R0 0 le_rfl X
    have hj : bracket X ^ (-B'.r + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by linarith)
    have hj0 : 0 ≤ bracket X ^ (-B'.r + 1) := Real.rpow_nonneg (bracket_pos X).le _
    have hC2 : 0 ≤ CC := by
      by_contra hneg
      have : B'.Cs 0 X ≤ 0 := h.2.trans
        (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (by positivity))
      linarith [B'.Cs_pos 0 X]
    constructor
    · calc c₀ ≤ cC * (bracket X ^ (-B'.r + 1) + B'.Rs 0 ^ (-B'.r + 1)) := by
            rw [hc₀]; exact mul_le_mul_of_nonneg_left (by linarith) hcC.le
        _ ≤ B'.Cs 0 X := h.1
    · calc B'.Cs 0 X ≤ CC * (bracket X ^ (-B'.r + 1) + B'.Rs 0 ^ (-B'.r + 1)) := h.2
        _ ≤ C₀ := by rw [hC₀]; exact mul_le_mul_of_nonneg_left (by linarith) hC2
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le hc₀pos ((hCs 0).1.trans (hCs 0).2)
  obtain ⟨KU, hKU⟩ := B'.P.vel_decay 0
  set KU' := max KU 0 with hKU'
  have hU : ∀ X, ‖B'.Ubar X‖ ≤ KU' := fun X => by
    have h := hKU X
    rw [norm_iteratedFDeriv_zero] at h
    have hj : bracket X ^ (-B'.P.r + 1 - ((0 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket X) (by push_cast; linarith)
    have hj0 : 0 ≤ bracket X ^ (-B'.P.r + 1 - ((0 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (bracket_pos X).le _
    calc ‖B'.Ubar X‖ = ‖velField B'.P.U X‖ := rfl
      _ ≤ KU * bracket X ^ (-B'.P.r + 1 - ((0 : ℕ) : ℝ)) := h
      _ ≤ KU' * 1 := mul_le_mul (le_max_left _ _) hj hj0 (le_max_right _ _)
      _ = KU' := mul_one _
  have hKU0 : 0 ≤ KU' := le_max_right _ _
  set A := 2 * (1 + KU' + C₀) with hA
  have hA0 : 0 ≤ A := by positivity
  have hjV : ∀ X (V : Vel 3), bracket V ≤ A * bracket (B'.Vring 0 X V) := fun X V => by
    have hle : ∀ v : Vel 3, bracket v ≤ 1 + ‖v‖ := fun v => by
      unfold bracket
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [norm_nonneg v]⟩
    have h1 : ‖V‖ ≤ KU' + C₀ * ‖B'.Vring 0 X V‖ := by
      have e := V_eq_Vring B' 0 X V
      calc ‖V‖ = ‖B'.Ubar X + B'.Cs 0 X • B'.Vring 0 X V‖ := by rw [← e]
        _ ≤ ‖B'.Ubar X‖ + ‖B'.Cs 0 X • B'.Vring 0 X V‖ := norm_add_le _ _
        _ ≤ KU' + C₀ * ‖B'.Vring 0 X V‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (B'.Cs_pos 0 X)]
          exact add_le_add (hU X) (mul_le_mul_of_nonneg_right (hCs X).2 (norm_nonneg _))
    have h2 := norm_le_bracket (B'.Vring 0 X V)
    have h3 := one_le_bracket (B'.Vring 0 X V)
    calc bracket V ≤ 1 + ‖V‖ := hle V
      _ ≤ 1 + KU' + C₀ * ‖B'.Vring 0 X V‖ := by linarith
      _ ≤ A * bracket (B'.Vring 0 X V) := by
        rw [hA]; nlinarith [norm_nonneg (B'.Vring 0 X V)]
  -- the profile in `V̊`
  set h : Vel 3 → ℝ := fun w => bracket w ^ m * gauss (1 / 5) w with hh
  have hhS : IsSchwartzFn h := by
    have htg : (fun w : Vel 3 => bracket w ^ m).HasTemperateGrowth := by
      have e : (fun w : Vel 3 => bracket w ^ m) = fun w => (1 + ‖w‖ ^ 2) ^ ((m : ℝ) / 2) := by
        funext w
        rw [bracket, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [e]; exact Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := Vel 3) _
    exact isSchwartzFn_tg_mul htg (isSchwartzFn_gauss (by norm_num))
  have hh0 : ∀ w, 0 ≤ h w := fun w => mul_nonneg (pow_nonneg (bracket_pos w).le _)
    (gauss_nonneg _ _)
  set D := K ^ 2 * c₀ ^ (-(2 * (β.abs : ℝ))) * A ^ m with hD
  have hpt : ∀ (X : Vel 3) (V : Vel 3), bracket X ^ (etaBar B'.r + 2 * α.abs) * bracket V ^ m *
      pdXV α β (FmPos B' l) X V ^ 2 ≤
        D * bracket X ^ (etaBar B'.r - 2 * l) * (B'.Cs 0 X ^ 3)⁻¹ * h (B'.Vring 0 X V) := by
    intro X V
    have hj := bracket_pos X
    have hC := B'.Cs_pos 0 X
    have h1 := hK B' ⟨rfl, rfl⟩ X V
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    have hw0 : 0 ≤ bracket X ^ (etaBar B'.r + 2 * α.abs) * bracket V ^ m :=
      mul_nonneg (Real.rpow_nonneg hj.le _) (pow_nonneg (bracket_pos V).le _)
    have e1 : (bracket X ^ (-l - α.abs)) ^ 2 * bracket X ^ (etaBar B'.r + 2 * α.abs) =
        bracket X ^ (etaBar B'.r - 2 * l) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le, ← Real.rpow_add hj]; congr 1; push_cast; ring
    have e2 : (B'.Cs 0 X ^ (-(3 / 2 : ℝ) - β.abs)) ^ 2 =
        (B'.Cs 0 X ^ 3)⁻¹ * B'.Cs 0 X ^ (-(2 * (β.abs : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le, ← Real.rpow_natCast (B'.Cs 0 X) 3,
        ← Real.rpow_neg hC.le, ← Real.rpow_add hC]; congr 1; push_cast; ring
    have e3 : B'.Cs 0 X ^ (-(2 * (β.abs : ℝ))) ≤ c₀ ^ (-(2 * (β.abs : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hc₀pos (hCs X).1 (by
        have : (0 : ℝ) ≤ β.abs := Nat.cast_nonneg _; linarith)
    have e4 : bracket V ^ m ≤ A ^ m * bracket (B'.Vring 0 X V) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (bracket_pos V).le (hjV X V) m
    calc bracket X ^ (etaBar B'.r + 2 * α.abs) * bracket V ^ m * pdXV α β (FmPos B' l) X V ^ 2
        ≤ bracket X ^ (etaBar B'.r + 2 * α.abs) * bracket V ^ m *
            (K * bracket X ^ (-l - α.abs) * B'.Cs 0 X ^ (-(3 / 2 : ℝ) - β.abs) *
              gauss (1 / 10) (B'.Vring 0 X V)) ^ 2 := mul_le_mul_of_nonneg_left h2 hw0
      _ = K ^ 2 * ((bracket X ^ (-l - α.abs)) ^ 2 * bracket X ^ (etaBar B'.r + 2 * α.abs)) *
            (B'.Cs 0 X ^ (-(3 / 2 : ℝ) - β.abs)) ^ 2 * bracket V ^ m *
              gauss (1 / 10) (B'.Vring 0 X V) ^ 2 := by ring
      _ = K ^ 2 * bracket X ^ (etaBar B'.r - 2 * l) * ((B'.Cs 0 X ^ 3)⁻¹ *
            B'.Cs 0 X ^ (-(2 * (β.abs : ℝ)))) * bracket V ^ m *
              gauss (1 / 5) (B'.Vring 0 X V) := by rw [e1, e2, gauss_sq]; norm_num
      _ ≤ K ^ 2 * bracket X ^ (etaBar B'.r - 2 * l) * ((B'.Cs 0 X ^ 3)⁻¹ *
            c₀ ^ (-(2 * (β.abs : ℝ)))) * (A ^ m * bracket (B'.Vring 0 X V) ^ m) *
              gauss (1 / 5) (B'.Vring 0 X V) := by
          have := Real.rpow_nonneg hj.le (etaBar B'.r - 2 * l)
          have := gauss_nonneg (1 / 5) (B'.Vring 0 X V)
          have := pow_nonneg (bracket_pos V).le m
          gcongr
      _ = _ := by rw [hD, hh]; ring
  have hint : Integrable (fun X : Vel 3 => bracket X ^ (etaBar B'.r - 2 * l)) :=
    integrable_bracket_rpow (by unfold etaBar; linarith)
  calc ∫⁻ X, ∫⁻ V, ENNReal.ofReal (bracket X ^ (etaBar B'.r + 2 * α.abs) * bracket V ^ m *
        pdXV α β (FmPos B' l) X V ^ 2)
      ≤ ∫⁻ X, ∫⁻ V, ENNReal.ofReal (D * bracket X ^ (etaBar B'.r - 2 * l) * (B'.Cs 0 X ^ 3)⁻¹) *
          ENNReal.ofReal (h (B'.Vring 0 X V)) := by
        refine lintegral_mono fun X => lintegral_mono fun V => ?_
        rw [← ENNReal.ofReal_mul (by
          have := Real.rpow_nonneg (bracket_pos X).le (etaBar B'.r - 2 * l)
          have := B'.Cs_pos 0 X
          have : 0 ≤ D := by rw [hD]; positivity
          positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt X V)
    _ = ∫⁻ X, ENNReal.ofReal (D * (∫ w, h w) * bracket X ^ (etaBar B'.r - 2 * l)) := by
        refine lintegral_congr fun X => ?_
        have := B'.Cs_pos 0 X
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_comp_Vring B' 0 X hhS hh0,
          ← ENNReal.ofReal_mul (by
            have := Real.rpow_nonneg (bracket_pos X).le (etaBar B'.r - 2 * l)
            have : 0 ≤ D := by rw [hD]; positivity
            positivity)]
        congr 1
        field_simp
    _ < ⊤ := (hint.const_mul _).lintegral_lt_top

/-- `F_{m,pos}` is microscopic: `P_m F_{m,pos} = F_{m,pos}` (idempotence of `P_m`, from the
orthonormality (2.20)). -/
theorem FmPos_micro (B' : Background) (l : ℝ) : B'.projMicro 0 (FmPos B' l) = FmPos B' l :=
  projMicro_projMicro B' 0 _

/-- `F_{m,pos}` is rotation invariant (`Ū(RX) = RŪ(X)`, `C̄_s(RX) = C̄_s(X)`). -/
theorem FmPos_rot (B' : Background) (l : ℝ) : IsRotInvariant (FmPos B' l) := by
  intro R X V
  have hj : bracket (R X) = bracket X := by simp [bracket]
  rw [FmPos_eq, FmPos_eq, hj, Cs_rot, Vring_rot, Gpos_rot]

/-- **(9.18)**: `‖F_{m,pos}‖²_{Yⁿ_{η̄}} ≲ₙ 1`, uniformly in `R₀ ≥ 1` (stated for the
`ℝ≥0∞`-valued square, which also records finiteness). -/
theorem FmPos_normSq_le (B : Background) (Wt : SpatialWeight) {l : ℝ} (hl : 3 * (B.r - 1) < l)
    (n : ℕ) (ν : ℝ) (hν : 0 < ν) : ∃ C : ℝ, ∀ B', B.Sibling B' →
      B'.YkNormSq Wt 0 ν n (etaBar B.r) (FmPos B' l) ≤ ENNReal.ofReal C := by
  choose K hK using fun p : MI × MI => FmPos_Dab_le B Wt l p.1 p.2
  have hint : Integrable (fun X : Vel 3 => bracket X ^ (etaBar B.r - 2 * l)) :=
    integrable_bracket_rpow (by unfold etaBar; linarith)
  have hJ : 0 ≤ ∫ X : Vel 3, bracket X ^ (etaBar B.r - 2 * l) :=
    integral_nonneg fun X => Real.rpow_nonneg (bracket_pos X).le _
  have hIG : 0 ≤ ∫ w, gauss (1 / 5) w := integral_nonneg fun w => gauss_nonneg _ _
  have hc : ∀ p : MI × MI, 0 ≤ Background.yCoeff ν n p.1 p.2 := fun p =>
    mul_nonneg (zpow_nonneg hν.le _) (by positivity)
  refine ⟨∑ p ∈ miPairs n, Background.yCoeff ν n p.1 p.2 *
    (K p ^ 2 * (∫ w, gauss (1 / 5) w) * ∫ X : Vel 3, bracket X ^ (etaBar B.r - 2 * l)),
    fun B' hB => ?_⟩
  unfold Background.YkNormSq
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hc p) (by positivity)]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [ENNReal.ofReal_mul (hc p)]
  exact mul_le_mul_right (YNormSq_Dab_FmPos_le B' Wt l _ p.1 p.2 (K p) (hK p B' hB) hint) _

/-- `(0 : MacroField)` is a radially symmetric macroscopic field. -/
theorem isRadialMacro_zero : IsRadialMacro (0 : MacroField) := fun R X => by
  simp [Prod.ext_iff]

/-! ### Elementary inequalities for the positivity of the initial datum -/

/-- The absolute value of `refPoly i w` is bounded above by `2 * (1 + ‖w‖ ^ 2)`. -/
theorem refPoly_abs_le (i : Fin 5) (w : Vel 3) : |refPoly i w| ≤ 2 * (1 + ‖w‖ ^ 2) := by
  have hk : √kappa ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; unfold kappa; norm_num
  have h6 : (1 : ℝ) ≤ √6 := by rw [Real.one_le_sqrt]; norm_num
  have hw := norm_le_one_add_sq ‖w‖
  have hc : ∀ j : Fin 3, |w j| ≤ ‖w‖ := fun j => by
    have := EuclideanSpace.norm_eq w
    have h := Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j))
    rw [Real.sqrt_sq (norm_nonneg _), ← this] at h
    simpa using h
  have hcoord : ∀ j : Fin 3, |√kappa * w j| ≤ 2 * (1 + ‖w‖ ^ 2) := fun j => by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [hc j, abs_nonneg (w j), Real.sqrt_nonneg kappa, norm_nonneg w]
  match i with
  | 0 => simp only [refPoly, abs_one]; nlinarith [sq_nonneg ‖w‖]
  | 1 => exact hcoord 0
  | 2 => exact hcoord 1
  | 3 => exact hcoord 2
  | 4 =>
    simp only [refPoly]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √6), div_le_iff₀ (by positivity)]
    have : |kappa * ‖w‖ ^ 2 - 3| ≤ 3 * (1 + ‖w‖ ^ 2) := by
      unfold kappa; rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖w‖]
    have h32 : (3 / 2 : ℝ) ≤ √6 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith [sq_nonneg ‖w‖]

/-- The absolute value of `Background.fmCoef w i` is bounded above by `4 * ‖w‖`. -/
theorem fmCoef_abs_le (w : Vel 3 × ℝ × ℝ) (i : Fin 5) :
    |Background.fmCoef w i| ≤ 4 * ‖w‖ := by
  have hP : |w.2.1| ≤ ‖w‖ := (norm_fst_le w.2).trans (norm_snd_le w)
  have hB : |w.2.2| ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
  have hU : ∀ j : Fin 3, |w.1 j| ≤ ‖w‖ := fun j => by
    refine le_trans ?_ (norm_fst_le w)
    have := EuclideanSpace.norm_eq w.1
    have h := Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ‖w.1 j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j))
    rw [Real.sqrt_sq (norm_nonneg _), ← this] at h
    simpa using h
  have hk : √kappa ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; unfold kappa; norm_num
  have h6 : (2 : ℝ) ≤ √6 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hn := norm_nonneg w
  fin_cases i
  · simp only [Background.fmCoef, Fin.zero_eta, Matrix.cons_val_zero]
    exact (abs_add_le _ _).trans (by linarith)
  all_goals simp only [Background.fmCoef, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; nlinarith [hU 0, abs_nonneg (w.1 0)]
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; nlinarith [hU 1, abs_nonneg (w.1 1)]
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; nlinarith [hU 2, abs_nonneg (w.1 2)]
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √6), div_le_iff₀ (by positivity)]
    have : |2 * w.2.1 - 3 * w.2.2| ≤ 5 * ‖w‖ := by
      rw [abs_le]; constructor <;> linarith [abs_le.mp hP, abs_le.mp hB]
    nlinarith

/-- A polynomial bound is eventually below `e^{(5/24)y}`. -/
theorem exp_ge_poly (q : ℝ) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y, Y ≤ y →
    q * (1 + y) ≤ Real.exp (5 / 24 * y) := by
  refine ⟨max 1 (4 * q / (5 / 24) ^ 2), le_trans zero_le_one (le_max_left _ _), fun y hy => ?_⟩
  have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hy2 : 4 * q / (5 / 24) ^ 2 ≤ y := (le_max_right _ _).trans hy
  have he := Real.quadratic_le_exp_of_nonneg (x := 5 / 24 * y) (by linarith)
  have h1 : 4 * q ≤ (5 / 24) ^ 2 * y := by
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < (5 / 24) ^ 2)).mp hy2; linarith
  nlinarith

/-- `µ^{1/2} Q ≤ µ^{1/4}` when `Q ≤ e^{(5/24)|w|²}`. -/
theorem sqrt_mu_mul_le {w : Vel 3} {Q : ℝ} (hQ : Q ≤ Real.exp (5 / 24 * ‖w‖ ^ 2)) :
    √(mu w) * Q ≤ mu w ^ (1 / 4 : ℝ) := by
  set c := (2 * π * (3 / 5) : ℝ) ^ (-(3 : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.two_le_pi]) (by norm_num)
  have hs : √(mu w) = √c * gauss (5 / 12) w := congrFun sqrt_mu_eq_gauss w
  rw [hs, mu_rpow_quarter, ← hc]
  have h1 : √c ≤ c ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (by norm_num)
  have h2 : gauss (5 / 12) w * Real.exp (5 / 24 * ‖w‖ ^ 2) = gauss (5 / 24) w := by
    unfold gauss; rw [← Real.exp_add]; ring_nf
  have hg := gauss_nonneg (5 / 12) w
  by_cases hQ0 : Q ≤ 0
  · have : √c * gauss (5 / 12) w * Q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.sqrt_nonneg _) hg) hQ0
    exact this.trans (mul_nonneg (Real.rpow_nonneg hc0.le _) (gauss_nonneg _ _))
  calc √c * gauss (5 / 12) w * Q ≤ √c * gauss (5 / 12) w * Real.exp (5 / 24 * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg (Real.sqrt_nonneg _) hg)
    _ = √c * gauss (5 / 24) w := by rw [mul_assoc, h2]
    _ ≤ c ^ (1 / 4 : ℝ) * gauss (5 / 24) w := mul_le_mul_of_nonneg_right h1 (gauss_nonneg _ _)

/-- The pointwise positivity argument of (9.21)–(9.22) in scalar form: with `s₀ = µ^{1/2}`,
`t₀ = µ^{1/4}`, `b = βdj` and error `E = b·S_A − β S_C` bounded by `bQ`, either `bQ ≤ 1/2`
or (for large `|w|²`) `s₀ Q ≤ t₀`; in both cases the bracket is at least `s₀/2`. -/
theorem half_lower_pt {s₀ t₀ β d j SA SC Q Lc Y q₀ wn : ℝ}
    (hs : 0 ≤ s₀) (ht : 0 ≤ t₀) (hβ : 0 ≤ β) (hd : 0 ≤ d) (hj : 0 ≤ j)
    (hE : |β * d * j * SA - β * SC| ≤ β * d * j * Q) (hQ0 : 0 ≤ Q)
    (hQle : Q ≤ q₀ * (1 + wn)) (hbj : β * j ≤ Lc) (hLd : Lc * (q₀ * (1 + Y)) * d ≤ 1 / 2)
    (hq₀ : 0 ≤ q₀) (hexp : Y ≤ wn → s₀ * Q ≤ t₀) :
    s₀ * s₀ / 2 ≤ s₀ * (s₀ + β * (d * j * (t₀ - SA * s₀) + SC * s₀)) := by
  set E := β * d * j * SA - β * SC with hEdef
  have hb0 : 0 ≤ β * d * j := by positivity
  have hkey : s₀ / 2 ≤ s₀ * (1 - E) + β * d * j * t₀ := by
    have hEle := le_abs_self E
    by_cases hcase : β * d * j * Q ≤ 1 / 2
    · nlinarith [mul_nonneg hb0 ht, mul_le_mul_of_nonneg_left (hEle.trans hE) hs]
    · push Not at hcase
      have hwY : Y ≤ wn := by
        by_contra hlt
        push Not at hlt
        have h1 : Q ≤ q₀ * (1 + Y) := hQle.trans (by nlinarith)
        have h2 : β * d * j ≤ Lc * d := by
          have := mul_le_mul_of_nonneg_right hbj hd; linarith
        have h3 : β * d * j * Q ≤ Lc * d * (q₀ * (1 + Y)) :=
          mul_le_mul h2 h1 hQ0 (le_trans hb0 h2)
        linarith
      have hsQ := hexp hwY
      nlinarith [mul_le_mul_of_nonneg_left hsQ hb0, mul_le_mul_of_nonneg_left (hEle.trans hE) hs]
  have e : s₀ * (s₀ + β * (d * j * (t₀ - SA * s₀) + SC * s₀)) =
      s₀ * (s₀ * (1 - E) + β * d * j * t₀) := by rw [hEdef]; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hkey hs]

/-! ### Pointwise bounds, sums and finiteness of the norms (auxiliary) -/

/-- **Pointwise bound of macro fields** (weighted Sobolev embedding in `X`, through `F_M`):
`‖W(X)‖ ≲ ⟨X⟩^{−(η+3)/2} ‖W‖_{X^k_η}` for even `k ≥ 3`, from `∫ F_M(W)(X, ·)² = Σᵢ cᵢ(W(X))²`,
`lwp_slice_L2_le` and `‖F_M(W)‖_{Y^k_η} ≲ ‖W‖_{X^k_η}`. -/
theorem macro_pointwise_le (B : Background) (Wt : SpatialWeight) (η : ℝ) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {k : ℕ} (hk : 3 ≤ k) (hke : Even k) (ϖ : ℝ) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsMacroRegular η W → ∀ X,
      ‖W X‖ ≤ C * bracket X ^ (-(η + 3) / 2) * XnNorm Wt k η ϖ W := by
  obtain ⟨Cs, hCs0, hCs⟩ := lwp_slice_L2_le Wt η hν hν1 hk
  obtain ⟨CF, hCF0, hCF⟩ := Background.CrossAux.YkNorm_FM_le_even B Wt hν hke η ϖ hϖ
  refine ⟨√(3 / 5 * Cs) * CF, by positivity, fun W hW X => ?_⟩
  have hsm : PhaseCalc.Sm (B.FM 0 W) := Background.FMAux.sm_FM B 0 hW.1
  have h1 := hCs B 0 _ hsm X
  have hfin := Background.CrossAux.YkNormSq_FM_lt_top B Wt le_rfl ν k hW
  have hY : B.YkNormSq Wt 0 ν k η (B.FM 0 W) =
      ENNReal.ofReal (B.YkNorm Wt 0 ν k η (B.FM 0 W) ^ 2) := by
    rw [Background.YkNorm, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
  have hL : ∫⁻ V, ENNReal.ofReal (B.FM 0 W X V ^ 2) =
      ENNReal.ofReal (∑ i, Background.fmCoef (W X) i ^ 2) := by
    simp_rw [B.FM_eq_sum 0 W X]
    exact Background.FMAux.lintegral_sum_basis_sq B _ 0 X
  have hj := bracket_pos X
  have hJη := Real.rpow_nonneg hj.le (-(η + 3))
  rw [hL, hY, ← ENNReal.ofReal_mul (mul_nonneg hCs0 hJη),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hCs0 hJη) (sq_nonneg _))] at h1
  have hX := hCF B ⟨rfl, rfl⟩ 0 le_rfl W hW
  have hXn : 0 ≤ XnNorm Wt k η ϖ W := Real.sqrt_nonneg _
  have hYn : 0 ≤ B.YkNorm Wt 0 ν k η (B.FM 0 W) := Real.sqrt_nonneg _
  have hJ : bracket X ^ (-(η + 3)) = (bracket X ^ (-(η + 3) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; norm_num
  have hsq : ‖W X‖ ^ 2 ≤ (√(3 / 5 * Cs) * CF * bracket X ^ (-(η + 3) / 2) *
      XnNorm Wt k η ϖ W) ^ 2 := by
    have hJ0 := Real.rpow_nonneg hj.le (-(η + 3) / 2)
    calc ‖W X‖ ^ 2 ≤ 3 / 5 * ∑ i, Background.fmCoef (W X) i ^ 2 := Implosion.norm_sq_le_fmCoef_mp _
      _ ≤ 3 / 5 * (Cs * bracket X ^ (-(η + 3)) * B.YkNorm Wt 0 ν k η (B.FM 0 W) ^ 2) := by
          gcongr
      _ ≤ 3 / 5 * (Cs * bracket X ^ (-(η + 3)) * (CF * XnNorm Wt k η ϖ W) ^ 2) := by
          gcongr
      _ = _ := by
          have h35 : (√(3 / 5 * Cs)) ^ 2 = 3 / 5 * Cs := Real.sq_sqrt (by positivity)
          rw [hJ]
          linear_combination (CF * bracket X ^ (-(η + 3) / 2) * XnNorm Wt k η ϖ W) ^ 2 * h35.symm
  have hnn : 0 ≤ √(3 / 5 * Cs) * CF * bracket X ^ (-(η + 3) / 2) * XnNorm Wt k η ϖ W :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hj.le _)) hXn
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn two_ne_zero).1 hsq


/-- If `W` is a regular macro field at weight exponent `η` and `η' ≤ η`, then `W` is a regular
macro field at weight exponent `η'`. -/
theorem isMacroRegular_mono_eta {η η' : ℝ} {W : MacroField} (hW : IsMacroRegular η W)
    (h : η' ≤ η) : IsMacroRegular η' W := by
  refine ⟨hW.1, fun n => lt_of_le_of_lt (lintegral_mono fun X => ?_) (hW.2 n)⟩
  gcongr
  exact one_le_bracket X

/-- `ε_s^p → 0` as `s → ∞` for `ω > 0`, `p > 0`. -/
theorem eps_rpow_tendsto {δ w p : ℝ} (hw : 0 < w) (hp : 0 < p) :
    Tendsto (fun s : ℝ => (δ * Real.exp (-(w * s))) ^ p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => δ * Real.exp (-(w * s))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hw)).const_mul δ
    simpa [Function.comp_def] using this
  have h2 := ((Real.continuous_rpow_const hp.le).tendsto 0).comp h1
  rwa [Real.zero_rpow hp.ne'] at h2

/-- `‖f + g‖²_{Y^k_η} ≤ 2‖f‖²_{Y^k_η} + 2‖g‖²_{Y^k_η}` for smooth `f`, `g`. -/
theorem YkNormSq_add_le (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (k : ℕ) (η : ℝ)
    {f g : PhaseFn} (hf : PhaseCalc.Sm f) (hg : PhaseCalc.Sm g) :
    B'.YkNormSq Wt s ν k η (fun X V => f X V + g X V) ≤
      2 * B'.YkNormSq Wt s ν k η f + 2 * B'.YkNormSq Wt s ν k η g := by
  unfold Background.YkNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have hD : B'.Dab Wt s p.1 p.2 (fun X V => f X V + g X V) =
      fun X V => B'.Dab Wt s p.1 p.2 f X V + B'.Dab Wt s p.1 p.2 g X V := by
    funext X V
    have h := Background.CrossAux.Dab_add_smul B' Wt s p.1 p.2 hf hg 1 1 X V
    simp only [one_smul, one_mul] at h
    exact h
  rw [hD]
  calc _ ≤ ENNReal.ofReal (Background.yCoeff ν k p.1 p.2) *
        (2 * YNormSq η (B'.Dab Wt s p.1 p.2 f) + 2 * YNormSq η (B'.Dab Wt s p.1 p.2 g)) := by
        gcongr
        exact Background.YNormSq_add_le_bs η (Implosion.Background.SpAux.continuous_Dab B' Wt s p.1
            p.2 hf)
    _ = _ := by ring

/-- `‖g‖²_{Y^{k'}_η} ≤ ‖g‖²_{Y^k_η}` for `k' ≤ k`, `0 < ν ≤ 1`. -/
theorem YkNormSq_mono_k (B' : Background) (Wt : SpatialWeight) (s : ℝ) {ν : ℝ} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {k' k : ℕ} (hk : k' ≤ k) (η : ℝ) (g : PhaseFn) :
    B'.YkNormSq Wt s ν k' η g ≤ B'.YkNormSq Wt s ν k η g := by
  unfold Background.YkNormSq
  have hsub : miPairs k' ⊆ miPairs k := fun q hq =>
    PhaseCalc.mem_miPairs.2 ((PhaseCalc.mem_miPairs.1 hq).trans hk)
  refine (Finset.sum_le_sum fun q _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => bot_le)
  gcongr ?_ * _
  refine ENNReal.ofReal_le_ofReal ?_
  unfold Background.yCoeff
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right_of_le_one₀ hν hν1 (by omega))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **Helper: `F_M(W)` is phase-regular for macro-regular `W`** (BCGJVY (C.15)–(C.24) with
velocity moments): the time slice at `s` of the family version `isRegularFamily_FM_rf`
(`Bootstrap/Setup/RegularFM.lean`), which holds for every `s ∈ ℝ`. -/
theorem isPhaseRegular_FM (B' : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {W : MacroField}
    (hW : IsMacroRegular η W) : IsPhaseRegular η (B'.FM s W) := by
  -- a time slice of the family version, which holds for all times (`hs` is not needed)
  have _ := hs; exact (B'.isRegularFamily_FM_rf hW).isPhaseRegular s

/-- If `g` belongs to the phase regularity class of spatial weight exponent `η` and `η' ≤ η`, then
`g` belongs to the phase regularity class of spatial weight exponent `η'`. -/
theorem isPhaseRegular_mono_eta {η η' : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g)
    (h : η' ≤ η) : IsPhaseRegular η' g := by
  refine ⟨hg.1, fun α β m => lt_of_le_of_lt (lintegral_mono fun X => lintegral_mono fun V => ?_)
    (hg.2 α β m)⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (bracket_pos V).le _)) (sq_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)

end KineticTheory.Landau.Implosion

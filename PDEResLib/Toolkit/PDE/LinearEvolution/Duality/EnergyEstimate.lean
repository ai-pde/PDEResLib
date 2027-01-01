import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.ViscousExistence
import PDEResLib.Toolkit.PDE.WeakSolutions.TestedWeakForm
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Calculus

/-!
# The energy estimate for the regularized problem

Let `u ∈ L²(0, T; V)` be a weak solution of the regularized problem
`∂ₜ u + S u + B(t) u + κ R u = F`, `u(0) = u₀` (`IsViscousWeakSolution`), and assume the Gårding
form is **bounded in time**, `‖b(t)‖ ≤ M₀`. Then `u` has a time derivative in `L²(0, T; V')` (in
the Gelfand triple `V ⊂ H ⊂ V'`, `LinearEvolutionData.memW_of_isViscousWeakSolution`), its
continuous representative `ũ` in `H` starts at `u₀`, and the Lions–Magenes energy identity with the
quasi-skewness, Gårding and coercivity inequalities and Grönwall's inequality give

  `‖ũ(t)‖²_H + c ∫₀ᵗ ‖u‖²_W + 2κ ∫₀ᵗ ‖u‖²_V ≤ (‖u₀‖²_H + c⁻¹ ∫₀ᵀ ‖F‖²_{W'}) e^{2B}`

on `[0, T]`, `B = ∫₀ᵀ a + (C_σ + κ C_r) T`
(`LinearEvolutionData.energy_le_of_isViscousWeakSolution`, Theorem 3 of the design note
`LINEAR-EVOLUTION-FRAMEWORK.md`). The bound does not depend on `M₀`;
the boundedness only makes the energy identity legitimate. The general case `b ∈ L²(0, T)` is
reduced to this one by truncating `b` in time (`Truncation.lean`).

## Main definitions

* `LinearEvolutionData.viscousDeriv κ r F u t ∈ V'`: the time derivative of a weak solution,
  `v ↦ ⟨F(t), v⟩ + σ(v, u(t)) − b(t; u(t), v) − κ r(u(t), v)`.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace ENNReal Interval ContDiff

noncomputable section

namespace PDEResLib

open TimeDependent

namespace LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- The **time derivative of a weak solution** of the regularized problem, as an element of `V'`:
`v ↦ ⟨F(t), v⟩ + σ(v, u(t)) − b(t; u(t), v) − κ r(u(t), v)`. -/
def viscousDeriv (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) (F : ℝ → StrongDual ℝ W) (u : ℝ → V) (t : ℝ) :
    StrongDual ℝ V :=
  (F t).comp P.incVW + P.skewForm.flip (P.ι (u t)) - P.gardingForm t (P.incVW (u t)) -
    κ • r (u t)

/-- Evaluation of the time derivative of a weak solution. -/
theorem viscousDeriv_apply (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) (F : ℝ → StrongDual ℝ W) (u : ℝ → V)
    (t : ℝ) (v : V) :
    P.viscousDeriv κ r F u t v = F t (P.incVW v) + P.skewForm v (P.ι (u t)) -
      P.gardingForm t (P.incVW (u t)) v - κ * r (u t) v := by
  simp [viscousDeriv]

variable {κ : ℝ} {r : V →L[ℝ] V →L[ℝ] ℝ} {u₀ : H} {F : ℝ → StrongDual ℝ W} {u : ℝ → V}

/-- The time derivative is square integrable when `b` is bounded. -/
theorem memLp_viscousDeriv (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ) {M₀ : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀) : MemLp (P.viscousDeriv κ r F u) 2 P.μ := by
  let L : StrongDual ℝ W →L[ℝ] StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V W ℝ).flip P.incVW
  have h1 : MemLp (fun t ↦ (F t).comp P.incVW) 2 P.μ := L.comp_memLp' hF
  have h2 : MemLp (fun t ↦ P.skewForm.flip (P.ι (u t))) 2 P.μ :=
    (P.skewForm.flip.comp P.ι).comp_memLp' hu
  have hw : MemLp (fun t ↦ P.incVW (u t)) 2 P.μ := P.incVW.comp_memLp' hu
  have h3 : MemLp (fun t ↦ P.gardingForm t (P.incVW (u t))) 2 P.μ := by
    refine MemLp.of_le_mul (F := W) hw (c := M₀)
      (Continuous.comp_aestronglyMeasurable₂ (g := fun (B : W →L[ℝ] V →L[ℝ] ℝ) (w : W) ↦ B w)
        (continuous_fst.clm_apply continuous_snd) P.memLp_gardingForm.aestronglyMeasurable
        hw.aestronglyMeasurable) ?_
    filter_upwards [hM] with t ht
    exact ((P.gardingForm t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h4 : MemLp (fun t ↦ κ • r (u t)) 2 P.μ :=
    MemLp.const_smul (F := StrongDual ℝ V) (r.comp_memLp' hu) κ
  exact MemLp.sub (E := StrongDual ℝ V) (MemLp.sub (E := StrongDual ℝ V)
    (MemLp.add (ε := StrongDual ℝ V) h1 h2) h3) h4

/-- **Testing a weak solution with `η(t) v`**: for `η` of class `C¹` vanishing on `[T, ∞)` and
`v ∈ V`, `−∫₀ᵀ η' ⟪u, v⟫_H = η(0) ⟪u₀, v⟫_H + ∫₀ᵀ η ⟨u', v⟩`. -/
theorem integral_deriv_mul_eq_of_isViscousWeakSolution (hF : MemLp F 2 P.μ)
    (hu : MemLp u 2 P.μ) {M₀ : ℝ} (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀)
    (hsol : P.IsViscousWeakSolution κ r u₀ F u) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hηT : ∀ t, P.T ≤ t → η t = 0) (v : V) :
    -∫ t in Ioo 0 P.T, P.gelfand.jι (u t) v * deriv η t =
      η 0 * ⟪u₀, P.ι v⟫ + ∫ t in Ioo 0 P.T, P.viscousDeriv κ r F u t v * η t := by
  have hηd : Differentiable ℝ η := (contDiff_one_iff_deriv.1 hη).1
  have e := hsol (fun t ↦ η t • v) ⟨hη.smul contDiff_const, fun t ht ↦ by simp [hηT t ht]⟩
  have hderiv (t : ℝ) : deriv (fun t ↦ η t • v) t = deriv η t • v :=
    ((hηd t).hasDerivAt.smul_const v).deriv
  have hq : IntegrableOn (fun t ↦ P.gelfand.jι (u t) v * deriv η t) (Ioo 0 P.T) :=
    integrableOn_apply_mul (P.gelfand.jι.comp_memLp' hu) v (contDiff_one_iff_deriv.1 hη).2
  have hw := integrableOn_apply_mul (P.memLp_viscousDeriv (κ := κ) (r := r) hF hu hM) v
    hη.continuous
  have hs := integrableOn_apply_mul hF (P.incVW v) hη.continuous
  rw [integral_congr_ae (g := fun t ↦ F t (P.incVW v) * η t - P.gelfand.jι (u t) v * deriv η t -
    P.viscousDeriv κ r F u t v * η t) (ae_of_all _ fun t ↦ by
      simp only [hderiv, viscousDeriv_apply, GelfandTriple.jι_apply, gelfand_ι, map_smul,
        inner_smul_right, smul_apply, smul_eq_mul]
      ring), integral_sub (Integrable.sub' hs hq) hw, integral_sub hs hq] at e
  simp only [dataFunctional, map_smul, inner_smul_right, smul_eq_mul, mul_comm (η _)] at e
  linarith

/-- **The time derivative of a weak solution**: if `b` is bounded in time, a weak solution
`u ∈ L²(0, T; V)` of the regularized problem has `u' = viscousDeriv κ r F u ∈ L²(0, T; V')` in the
Gelfand triple `V ⊂ H ⊂ V'`. -/
theorem memW_of_isViscousWeakSolution (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ) {M₀ : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀) (hsol : P.IsViscousWeakSolution κ r u₀ F u) :
    P.gelfand.MemW 0 P.T 2 2 u (P.viscousDeriv κ r F u) :=
  P.gelfand.memW_of_forall_weak_initial P.T_pos (S := univ) (by simp) one_le_two one_le_two hu
    (P.memLp_viscousDeriv hF hu hM) u₀ fun v _ _ hη hηT ↦
      P.integral_deriv_mul_eq_of_isViscousWeakSolution hF hu hM hsol
        (hη.of_le (by exact_mod_cast le_top)) hηT v

/-- **The initial value**: the continuous representative in `H` of a weak solution of the
regularized problem (`b` bounded in time) starts at `u₀`. -/
theorem continuousRep_zero_of_isViscousWeakSolution (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ)
    {M₀ : ℝ} (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀)
    (hsol : P.IsViscousWeakSolution κ r u₀ F u) : P.gelfand.continuousRep 0 P.T u 0 = u₀ :=
  (P.memW_of_isViscousWeakSolution hF hu hM hsol).continuousRep_left_eq_of_forall_weak_initial
    P.T_pos (S := univ) (by simp) u₀ fun v _ _ hη hηT ↦
      P.integral_deriv_mul_eq_of_isViscousWeakSolution hF hu hM hsol
        (hη.of_le (by exact_mod_cast le_top)) hηT v

/-- The pointwise energy inequality for a weak solution of the regularized problem. -/
private theorem two_mul_viscousDeriv_apply_le {Cr : ℝ} (hκ : 0 ≤ κ)
    (hr : ∀ v, ‖v‖ ^ 2 - Cr * ‖P.ι v‖ ^ 2 ≤ r v v) :
    ∀ᵐ τ ∂P.μ, 2 * P.viscousDeriv κ r F u τ (u τ) +
        (P.gardingConst * ‖P.incVW (u τ)‖ ^ 2 + 2 * κ * ‖u τ‖ ^ 2) ≤ ‖F τ‖ ^ 2 / P.gardingConst +
          2 * (P.gardingCoeff τ + (P.skewConst + κ * Cr)) * ‖P.ι (u τ)‖ ^ 2 := by
  have hc := P.gardingConst_pos
  filter_upwards [P.garding] with τ hg
  have hgt := hg (u τ)
  rw [← ι_apply] at hgt
  have hs := (abs_le.1 (P.abs_skewForm_ι_self_le (u τ))).2
  have hrt := mul_le_mul_of_nonneg_left (hr (u τ)) hκ
  have hF : F τ (P.incVW (u τ)) ≤ ‖F τ‖ * ‖P.incVW (u τ)‖ :=
    (le_abs_self _).trans ((F τ).le_opNorm _)
  have hY : 2 * (‖F τ‖ * ‖P.incVW (u τ)‖) ≤
      ‖F τ‖ ^ 2 / P.gardingConst + P.gardingConst * ‖P.incVW (u τ)‖ ^ 2 := by
    rw [div_add' _ _ _ hc.ne', le_div_iff₀ hc]
    nlinarith [sq_nonneg (‖F τ‖ - P.gardingConst * ‖P.incVW (u τ)‖)]
  rw [viscousDeriv_apply]
  nlinarith

/-- **The energy estimate for the regularized problem** (Theorem 3). Let `b` be bounded in time,
`κ ≥ 0`, `r(v, v) ≥ ‖v‖²_V − C_r ‖v‖²_H` (`C_r ≥ 0`), `F ∈ L²(0, T; W')`, and let
`u ∈ L²(0, T; V)` be a weak solution of the regularized problem, with continuous representative
`ũ` in `H`. Then `ũ(0) = u₀` and for `t ∈ [0, T]`

  `‖ũ(t)‖²_H + c ∫₀ᵗ ‖u‖²_W + 2κ ∫₀ᵗ ‖u‖²_V ≤ (‖u₀‖²_H + c⁻¹ ∫₀ᵀ ‖F‖²_{W'}) e^{2B}`,

`B = backwardRate κ C_r = ∫₀ᵀ a + (C_σ + κ C_r) T`. The bound does not depend on the bound of
`b`. -/
theorem energy_le_of_isViscousWeakSolution {Cr : ℝ} (hκ : 0 ≤ κ) (hCr : 0 ≤ Cr)
    (hr : ∀ v, ‖v‖ ^ 2 - Cr * ‖P.ι v‖ ^ 2 ≤ r v v) (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ)
    {M₀ : ℝ} (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀)
    (hsol : P.IsViscousWeakSolution κ r u₀ F u) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    ‖P.gelfand.continuousRep 0 P.T u t‖ ^ 2 +
        P.gardingConst * (∫ s in 0..t, ‖P.incVW (u s)‖ ^ 2) + 2 * κ * (∫ s in 0..t, ‖u s‖ ^ 2) ≤
      (‖u₀‖ ^ 2 + (∫ s in Ioo 0 P.T, ‖F s‖ ^ 2) / P.gardingConst) *
        Real.exp (2 * P.backwardRate κ Cr) := by
  have hT := P.T_pos
  have hc0 := P.gardingConst_pos
  have hW := P.memW_of_isViscousWeakSolution hF hu hM hsol
  have h0 := P.continuousRep_zero_of_isViscousWeakSolution hF hu hM hsol
  have hX : IntervalIntegrable (fun s ↦ P.gardingConst * ‖P.incVW (u s)‖ ^ 2) volume 0 P.T :=
    (intervalIntegrable_norm_sq hT.le (P.incVW.comp_memLp' hu)).const_mul P.gardingConst
  have hN := (intervalIntegrable_norm_sq hT.le hu).const_mul (2 * κ)
  have hS := (intervalIntegrable_norm_sq hT.le hF).div_const P.gardingConst
  have he := (hW.intervalIntegrable_apply ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩).const_mul 2
  have hβ := (P.intervalIntegrable_gardingCoeff.add
    (intervalIntegrable_const (c := P.skewConst + κ * Cr))).const_mul 2
  have hEc : ContinuousOn (fun s ↦ ‖P.gelfand.continuousRep 0 P.T u s‖ ^ 2) (Icc 0 P.T) :=
    (hW.continuousOn_continuousRep hT).norm.pow 2
  have hE : ∀ s ∈ Icc 0 P.T, ‖P.gelfand.continuousRep 0 P.T u s‖ ^ 2 ≤
      ‖u₀‖ ^ 2 + ∫ τ in 0..s, 2 * P.viscousDeriv κ r F u τ (u τ) := fun s hs ↦ by
    rw [← h0, ← hW.norm_continuousRep_sq_sub_eq hT ⟨le_rfl, hT.le⟩ hs, add_sub_cancel]
  have hle : ∀ᵐ s ∂P.μ, 2 * P.viscousDeriv κ r F u s (u s) +
      (P.gardingConst * ‖P.incVW (u s)‖ ^ 2 + 2 * κ * ‖u s‖ ^ 2) ≤ ‖F s‖ ^ 2 / P.gardingConst +
        2 * (P.gardingCoeff s + (P.skewConst + κ * Cr)) *
          ‖P.gelfand.continuousRep 0 P.T u s‖ ^ 2 := by
    filter_upwards [P.two_mul_viscousDeriv_apply_le hκ hr, hW.continuousRep_ae_eq hT] with s h1 h2
    rwa [h2]
  have key := add_integral_le_mul_exp_of_ae_add_le
    (E := fun s ↦ ‖P.gelfand.continuousRep 0 P.T u s‖ ^ 2)
    (e := fun s ↦ 2 * P.viscousDeriv κ r F u s (u s)) (S := fun s ↦ ‖F s‖ ^ 2 / P.gardingConst)
    (D := fun s ↦ P.gardingConst * ‖P.incVW (u s)‖ ^ 2 + 2 * κ * ‖u s‖ ^ 2)
    (β := fun s ↦ 2 * (P.gardingCoeff s + (P.skewConst + κ * Cr))) (sq_nonneg ‖u₀‖)
    hEc he (hX.add hN) hS hβ
    (fun s ↦ by positivity) (fun s ↦ by positivity)
    (P.gardingCoeff_nonneg.mono fun s hs ↦ by have := P.skewConst_nonneg; positivity) hE hle ht
  have ht' : uIcc 0 t ⊆ uIcc 0 P.T := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  rwa [intervalIntegral.integral_add (hX.mono_set ht') (hN.mono_set ht'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← add_assoc,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    P.intervalIntegral_backwardCoeff, intervalIntegral_eq_setIntegral_Ioo hT.le] at key

end LinearEvolutionData

end PDEResLib

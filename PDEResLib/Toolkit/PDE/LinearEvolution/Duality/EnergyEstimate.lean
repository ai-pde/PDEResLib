import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.ViscousExistence
import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.DualityExistence
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Calculus
import PDEResLib.Toolkit.ODE.GronwallIntegral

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
  have h1 : MemLp (fun t => (F t).comp P.incVW) 2 P.μ := L.comp_memLp' hF
  have h2 : MemLp (fun t => P.skewForm.flip (P.ι (u t))) 2 P.μ :=
    (P.skewForm.flip.comp P.ι).comp_memLp' hu
  have hw : MemLp (fun t => P.incVW (u t)) 2 P.μ := P.incVW.comp_memLp' hu
  have h3 : MemLp (fun t => P.gardingForm t (P.incVW (u t))) 2 P.μ := by
    refine MemLp.of_le_mul (F := W) hw (c := M₀)
      (Continuous.comp_aestronglyMeasurable₂ (g := fun (B : W →L[ℝ] V →L[ℝ] ℝ) (w : W) => B w)
        (continuous_fst.clm_apply continuous_snd) P.memLp_gardingForm.aestronglyMeasurable hw.aestronglyMeasurable) ?_
    filter_upwards [hM] with t ht
    exact ((P.gardingForm t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h4 : MemLp (fun t => κ • r (u t)) 2 P.μ :=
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
  have hd : Continuous (deriv η) := (contDiff_one_iff_deriv.1 hη).2
  have hηd : Differentiable ℝ η := (contDiff_one_iff_deriv.1 hη).1
  have htest : (fun t => η t • v) ∈ backwardTests V P.T :=
    ⟨hη.smul contDiff_const, fun t ht => by simp [hηT t ht]⟩
  have e := hsol _ htest
  have hderiv : ∀ t, deriv (fun t => η t • v) t = deriv η t • v := fun t =>
    (hηd t).hasDerivAt.smul_const v |>.deriv
  -- integrability of the two pieces
  have hq : IntegrableOn (fun t => P.gelfand.jι (u t) v * deriv η t) (Ioo 0 P.T) :=
    IntegrableOn.mul_continuousOn_of_subset
      (((P.gelfand.jι.comp_memLp' hu).integrable one_le_two).apply_continuousLinearMap v)
      hd.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hw : IntegrableOn (fun t => P.viscousDeriv κ r F u t v * η t) (Ioo 0 P.T) :=
    IntegrableOn.mul_continuousOn_of_subset
      (((P.memLp_viscousDeriv hF hu hM).integrable one_le_two).apply_continuousLinearMap v)
      hη.continuous.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hs : IntegrableOn (fun t => F t (P.incVW v) * η t) (Ioo 0 P.T) :=
    IntegrableOn.mul_continuousOn_of_subset
      ((hF.integrable one_le_two).apply_continuousLinearMap (P.incVW v))
      hη.continuous.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have e1 : ∫ t in Ioo 0 P.T, (-⟪P.ι (u t), P.ι (deriv (fun t => η t • v) t)⟫ -
      P.skewForm (η t • v) (P.ι (u t)) + P.gardingForm t (P.incVW (u t)) (η t • v) +
      κ * r (u t) (η t • v)) = ∫ t in Ioo 0 P.T, (F t (P.incVW v) * η t -
        P.gelfand.jι (u t) v * deriv η t - P.viscousDeriv κ r F u t v * η t) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hderiv, viscousDeriv_apply, GelfandTriple.jι_apply, gelfand_ι, map_smul,
      inner_smul_right, smul_apply, smul_eq_mul]
    ring
  have hsq : IntegrableOn (fun t => F t (P.incVW v) * η t - P.gelfand.jι (u t) v * deriv η t)
      (Ioo 0 P.T) := hs.sub hq
  rw [e1, integral_sub hsq hw, integral_sub hs hq] at e
  simp only [dataFunctional, map_smul, inner_smul_right, smul_eq_mul] at e
  rw [integral_congr_ae (g := fun t => F t (P.incVW v) * η t)
    (Eventually.of_forall fun t => mul_comm _ _)] at e
  linarith

/-- **The time derivative of a weak solution**: if `b` is bounded in time, a weak solution
`u ∈ L²(0, T; V)` of the regularized problem has `u' = viscousDeriv κ r F u ∈ L²(0, T; V')` in the
Gelfand triple `V ⊂ H ⊂ V'`. -/
theorem memW_of_isViscousWeakSolution (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ) {M₀ : ℝ}
    (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀) (hsol : P.IsViscousWeakSolution κ r u₀ F u) :
    P.gelfand.MemW 0 P.T 2 2 u (P.viscousDeriv κ r F u) := by
  have hw := P.memLp_viscousDeriv (κ := κ) (r := r) hF hu hM
  have hj : MemLp (fun t => P.gelfand.jι (u t)) 2 P.μ := P.gelfand.jι.comp_memLp' hu
  have hji : IntegrableOn (fun t => P.gelfand.jι (u t)) (Ioo 0 P.T) := hj.integrable one_le_two
  have hwi : IntegrableOn (P.viscousDeriv κ r F u) (Ioo 0 P.T) := hw.integrable one_le_two
  refine ⟨hu, hw, hji.locallyIntegrableOn, hwi.locallyIntegrableOn, fun φ => ?_⟩
  have hφT : ∀ t, P.T ≤ t → φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => (not_lt.2 ht) (φ.tsupport_subset h).2
  have hφ0 : φ 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl 0) (φ.tsupport_subset h).1
  ext v
  have key := P.integral_deriv_mul_eq_of_isViscousWeakSolution hF hu hM hsol
    (φ.contDiff.of_le (by exact_mod_cast le_top)) hφT v
  change (∫ x in Ioo 0 P.T, fderiv ℝ φ x 1 • P.gelfand.jι (u x)) v =
    (-∫ x in Ioo 0 P.T, φ x • P.viscousDeriv κ r F u x) v
  have hI1 : Integrable (fun x => fderiv ℝ φ x 1 • P.gelfand.jι (u x)) P.μ :=
    (integrable_fderiv_testFunction_smul φ 1 hji.locallyIntegrableOn).integrableOn
  have hI2 : Integrable (fun x => φ x • P.viscousDeriv κ r F u x) P.μ :=
    (integrable_testFunction_smul φ hwi.locallyIntegrableOn).integrableOn
  rw [neg_apply, ContinuousLinearMap.integral_apply hI1,
    ContinuousLinearMap.integral_apply hI2]
  simp only [smul_apply, smul_eq_mul]
  rw [hφ0, zero_mul, zero_add] at key
  have e1 : ∫ x in Ioo 0 P.T, fderiv ℝ φ x 1 * P.gelfand.jι (u x) v =
      ∫ x in Ioo 0 P.T, P.gelfand.jι (u x) v * deriv φ x :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [deriv]; exact mul_comm _ _)
  have e2 : ∫ x in Ioo 0 P.T, φ x * P.viscousDeriv κ r F u x v =
      ∫ x in Ioo 0 P.T, P.viscousDeriv κ r F u x v * φ x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [e1, e2]
  linarith

/-- **The initial value**: the continuous representative in `H` of a weak solution of the
regularized problem (`b` bounded in time) starts at `u₀`. -/
theorem continuousRep_zero_of_isViscousWeakSolution (hF : MemLp F 2 P.μ) (hu : MemLp u 2 P.μ)
    {M₀ : ℝ} (hM : ∀ᵐ t ∂P.μ, ‖P.gardingForm t‖ ≤ M₀)
    (hsol : P.IsViscousWeakSolution κ r u₀ F u) : P.gelfand.continuousRep 0 P.T u 0 = u₀ := by
  have hT := P.T_pos
  have hW := P.memW_of_isViscousWeakSolution hF hu hM hsol
  have hc := hW.continuousOn_continuousRep hT
  have hae := hW.continuousRep_ae_eq hT
  apply P.gelfand.j_injective
  ext v
  rw [GelfandTriple.j_apply, GelfandTriple.j_apply, gelfand_ι]
  have hwi : IntegrableOn (fun t => P.viscousDeriv κ r F u t v) (Ioo 0 P.T) :=
    ((P.memLp_viscousDeriv hF hu hM).integrable one_le_two).apply_continuousLinearMap v
  have hqi : IntegrableOn (fun t => P.gelfand.jι (u t) v) (Ioo 0 P.T) :=
    ((P.gelfand.jι.comp_memLp' hu).integrable one_le_two).apply_continuousLinearMap v
  have hprim : ∀ᵐ t ∂P.μ, P.gelfand.jι (u t) v =
      ⟪u₀, P.ι v⟫ + ∫ s in 0..t, P.viscousDeriv κ r F u s v :=
    ae_eq_add_integral_of_forall_integral_mul_deriv_eq hqi.locallyIntegrableOn hwi
      fun η hη hηT => P.integral_deriv_mul_eq_of_isViscousWeakSolution hF hu hM hsol
        (hη.of_le (by exact_mod_cast le_top)) hηT v
  have hc₂ : ContinuousOn (fun t => ⟪u₀, P.ι v⟫ + ∫ s in 0..t, P.viscousDeriv κ r F u s v)
      (Icc 0 P.T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 0) (b := P.T) (f := fun t => P.viscousDeriv κ r F u t v)
      (by rw [uIcc_of_le hT.le, IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hwi)
    rw [uIcc_of_le hT.le] at this
    exact continuousOn_const.add this
  let q (t : ℝ) := ⟪P.gelfand.continuousRep 0 P.T u t, P.ι v⟫
  let w (t : ℝ) := ⟪u₀, P.ι v⟫ + ∫ s in 0..t, P.viscousDeriv κ r F u s v
  have hqc : ContinuousOn q (Icc 0 P.T) := hc.inner continuousOn_const
  have hqw : q =ᵐ[P.μ] w := by
    filter_upwards [hae, hprim] with t h1 h2
    change ⟪P.gelfand.continuousRep 0 P.T u t, P.ι v⟫ = w t
    rw [h1, show w t = P.gelfand.jι (u t) v from h2.symm,
      GelfandTriple.jι_apply, gelfand_ι]
  have h0 : q 0 = ⟪u₀, P.ι v⟫ := by
    have heq : EqOn q w (Icc 0 P.T) := eqOn_Icc_of_ae_eq hT hqc hc₂ hqw
    exact (heq ⟨le_rfl, hT.le⟩).trans (by simp [w])
  exact h0

/-- Interval integrability on `[0, t] ⊆ [0, T]` from integrability on `(0, T)`. -/
private theorem intervalIntegrable_of_integrableOn {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 P.T))
    {t : ℝ} (ht : t ∈ Icc 0 P.T) : IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
    ((show IntegrableOn f (Icc 0 P.T) by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hf).mono_set
        (Icc_subset_Icc le_rfl ht.2))

/-- The pointwise energy inequality for a weak solution of the regularized problem. -/
private theorem two_mul_viscousDeriv_apply_le {Cr : ℝ} (hκ : 0 ≤ κ)
    (hr : ∀ v, ‖v‖ ^ 2 - Cr * ‖P.ι v‖ ^ 2 ≤ r v v) :
    ∀ᵐ τ ∂P.μ, 2 * P.viscousDeriv κ r F u τ (u τ) ≤
      ‖F τ‖ ^ 2 / P.gardingConst - P.gardingConst * ‖P.incVW (u τ)‖ ^ 2 -
        2 * κ * ‖u τ‖ ^ 2 +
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
  have hcont := hW.continuousOn_continuousRep hT
  have hae := hW.continuousRep_ae_eq hT
  have h0 := P.continuousRep_zero_of_isViscousWeakSolution hF hu hM hsol
  set ũ := P.gelfand.continuousRep 0 P.T u
  set β : ℝ → ℝ := fun s => P.gardingCoeff s + (P.skewConst + κ * Cr)
  have hβi : IntegrableOn β (Ioo 0 P.T) :=
    P.integrableOn_gardingCoeff.add (integrableOn_const (by simp))
  have hβ0 : ∀ᵐ s ∂P.μ, 0 ≤ β s := P.gardingCoeff_nonneg.mono fun s hs =>
    add_nonneg hs (add_nonneg P.skewConst_nonneg (mul_nonneg hκ hCr))
  -- integrability
  have hFi : IntegrableOn (fun s => ‖F s‖ ^ 2) (Ioo 0 P.T) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hXi : IntegrableOn (fun s => ‖P.incVW (u s)‖ ^ 2) (Ioo 0 P.T) :=
    (memLp_two_iff_integrable_sq_norm (P.incVW.comp_memLp' hu).aestronglyMeasurable).1 (P.incVW.comp_memLp' hu)
  have hNi : IntegrableOn (fun s => ‖u s‖ ^ 2) (Ioo 0 P.T) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hEc : ContinuousOn (fun s => ‖ũ s‖ ^ 2) (Icc 0 P.T) := (hcont.norm).pow 2
  have hβEi : IntegrableOn (fun s => β s * ‖ũ s‖ ^ 2) (Ioo 0 P.T) :=
    hβi.mul_continuousOn_of_subset hEc measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  -- the integrated energy inequality on `[0, τ]`
  have hint : ∀ τ ∈ Icc 0 P.T, ‖ũ τ‖ ^ 2 + P.gardingConst * (∫ s in 0..τ, ‖P.incVW (u s)‖ ^ 2) +
      2 * κ * (∫ s in 0..τ, ‖u s‖ ^ 2) ≤ ‖u₀‖ ^ 2 + (∫ s in 0..τ, ‖F s‖ ^ 2) / P.gardingConst +
        ∫ s in 0..τ, 2 * β s * ‖ũ s‖ ^ 2 := by
    intro τ hτ
    have hE : ‖ũ τ‖ ^ 2 = ‖ũ 0‖ ^ 2 + 2 * ∫ s in 0..τ, P.viscousDeriv κ r F u s (u s) :=
      hW.norm_continuousRep_sq_eq hT ⟨le_rfl, hT.le⟩ hτ
    rw [h0] at hE
    have hmono : ∫ s in 0..τ, 2 * P.viscousDeriv κ r F u s (u s) ≤
        ∫ s in 0..τ, (‖F s‖ ^ 2 / P.gardingConst - P.gardingConst * ‖P.incVW (u s)‖ ^ 2 -
          2 * κ * ‖u s‖ ^ 2 + 2 * β s * ‖ũ s‖ ^ 2) := by
      refine intervalIntegral.integral_mono_ae_restrict hτ.1
        ((hW.intervalIntegrable_apply ⟨le_rfl, hT.le⟩ hτ).const_mul 2)
        ((((P.intervalIntegrable_of_integrableOn hFi hτ).div_const _).sub
          ((P.intervalIntegrable_of_integrableOn hXi hτ).const_mul _)).sub
          ((P.intervalIntegrable_of_integrableOn hNi hτ).const_mul _) |>.add
          (((P.intervalIntegrable_of_integrableOn hβEi hτ).const_mul 2).congr ?_)) ?_
      · exact fun s _ => by ring
      · have h1 : ∀ᵐ s ∂volume.restrict (Icc 0 τ), s ∈ Ioo 0 P.T → ũ s = P.ι (u s) := by
          have := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hτ.2)
            (show ∀ᵐ s ∂volume.restrict (Icc 0 P.T), ũ s = P.ι (u s) by
              rw [← restrict_Ioo_eq_restrict_Icc]; exact hae)
          exact this.mono fun s hs _ => hs
        have h2 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hτ.2)
          (show ∀ᵐ s ∂volume.restrict (Icc 0 P.T), 2 * P.viscousDeriv κ r F u s (u s) ≤
            ‖F s‖ ^ 2 / P.gardingConst - P.gardingConst * ‖P.incVW (u s)‖ ^ 2 -
              2 * κ * ‖u s‖ ^ 2 + 2 * β s * ‖P.ι (u s)‖ ^ 2 by
            rw [← restrict_Ioo_eq_restrict_Icc]
            exact P.two_mul_viscousDeriv_apply_le hκ hr)
        have h3 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hτ.2)
          (show ∀ᵐ s ∂volume.restrict (Icc 0 P.T), ũ s = P.ι (u s) by
            rw [← restrict_Ioo_eq_restrict_Icc]; exact hae)
        filter_upwards [h2, h3] with s hs1 hs3
        rw [hs3]; exact hs1
    have iF := P.intervalIntegrable_of_integrableOn hFi hτ
    have iX := P.intervalIntegrable_of_integrableOn hXi hτ
    have iN := P.intervalIntegrable_of_integrableOn hNi hτ
    have iβE := P.intervalIntegrable_of_integrableOn hβEi hτ
    have iβE2 : IntervalIntegrable (fun s => 2 * β s * ‖ũ s‖ ^ 2) volume 0 τ :=
      (iβE.const_mul 2).congr fun s _ => by ring
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    · have e2 := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := τ) 2
        (fun s => P.viscousDeriv κ r F u s (u s))
      have e3 := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := τ) (2 * κ)
        (fun s => ‖u s‖ ^ 2)
      linarith
    all_goals first
      | exact (((iF.div_const _).sub (iX.const_mul _)).sub (iN.const_mul _))
      | exact iβE2
      | exact ((iF.div_const _).sub (iX.const_mul _))
      | exact iN.const_mul _
      | exact iF.div_const _
      | exact iX.const_mul _
  -- Grönwall's inequality for `ψ = ‖ũ‖² + c ∫₀^· ‖u‖²_W + 2κ ∫₀^· ‖u‖²_V`
  have hβ0' : ∀ᵐ s ∂volume.restrict (Icc 0 P.T), 0 ≤ β s := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact hβ0
  have hβI : IntervalIntegrable β volume 0 P.T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hβi
  have hprim : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioo 0 P.T) →
      ContinuousOn (fun τ => ∫ s in 0..τ, f s) (Icc 0 P.T) := fun {f} hf => by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := P.T)
      (f := f) (by rw [uIcc_of_le hT.le, IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hf)
    rwa [uIcc_of_le hT.le] at this
  set ψ : ℝ → ℝ := fun τ => ‖ũ τ‖ ^ 2 + P.gardingConst * (∫ s in 0..τ, ‖P.incVW (u s)‖ ^ 2) +
    2 * κ * (∫ s in 0..τ, ‖u s‖ ^ 2)
  have hψc : ContinuousOn ψ (Icc 0 P.T) :=
    (hEc.add ((hprim hXi).const_smul P.gardingConst)).add ((hprim hNi).const_smul (2 * κ))
  have hψE : ∀ τ ∈ Icc 0 P.T, ‖ũ τ‖ ^ 2 ≤ ψ τ := fun τ hτ => by
    have h1 : 0 ≤ ∫ s in 0..τ, ‖P.incVW (u s)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hτ.1 fun _ _ => by positivity
    have h2 : 0 ≤ ∫ s in 0..τ, ‖u s‖ ^ 2 := intervalIntegral.integral_nonneg hτ.1 fun _ _ => by
      positivity
    simp only [ψ]; nlinarith
  have hβψ : IntervalIntegrable (fun s => 2 * β s * ψ s) volume 0 P.T := by
    refine ((hβI.mul_continuousOn (by rwa [uIcc_of_le hT.le])).const_mul 2).congr fun s _ => ?_
    ring
  set K := ‖u₀‖ ^ 2 + (∫ s in Ioo 0 P.T, ‖F s‖ ^ 2) / P.gardingConst
  have hFmono : ∀ τ ∈ Icc 0 P.T, ∫ s in 0..τ, ‖F s‖ ^ 2 ≤ ∫ s in Ioo 0 P.T, ‖F s‖ ^ 2 :=
    fun τ hτ => by
      rw [← intervalIntegral_eq_setIntegral_Ioo hT.le]
      exact intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
        (Eventually.of_forall fun _ => by positivity)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hFi)
  have hG : ∀ τ ∈ Icc 0 P.T, ψ τ ≤ K + ∫ s in 0..τ, 2 * β s * ψ s := fun τ hτ => by
    have h1 := hint τ hτ
    have h2 : ∫ s in 0..τ, 2 * β s * ‖ũ s‖ ^ 2 ≤ ∫ s in 0..τ, 2 * β s * ψ s := by
      refine intervalIntegral.integral_mono_ae_restrict hτ.1
        ((P.intervalIntegrable_of_integrableOn hβEi hτ).const_mul 2 |>.congr fun s _ => by ring)
        (hβψ.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact hτ))) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hτ.2) hβ0',
        ae_restrict_mem measurableSet_Icc] with s hs hsI
      exact mul_le_mul_of_nonneg_left (hψE s ⟨hsI.1, hsI.2.trans hτ.2⟩) (by linarith)
    have h3 := div_le_div_of_nonneg_right (hFmono τ hτ) hc0.le
    simp only [ψ, K] at h1 ⊢
    linarith
  have hgr := le_mul_exp_of_le_add_integral_mul_const (hβI.const_mul 2)
    (hβ0'.mono fun s hs => by linarith) hβψ hG ht
  have hK : 0 ≤ K := by
    simp only [K]
    have : 0 ≤ ∫ s in Ioo 0 P.T, ‖F s‖ ^ 2 := setIntegral_nonneg measurableSet_Ioo fun _ _ => by
      positivity
    positivity
  have hexp : ∫ s in 0..t, 2 * β s ≤ 2 * P.backwardRate κ Cr := by
    rw [← P.intervalIntegral_backwardCoeff κ Cr, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hβ0').mono fun s hs => by
        simp only [Pi.zero_apply]; linarith) (hβI.const_mul 2)
  exact hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hK)

end LinearEvolutionData

end PDEResLib

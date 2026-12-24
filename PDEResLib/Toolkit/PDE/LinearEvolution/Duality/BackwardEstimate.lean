import PDEResLib.Toolkit.PDE.LinearEvolution.Setting
import PDEResLib.Toolkit.ODE.AbsolutelyContinuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The backward energy estimate for the regularized adjoint problem

For a backward test `h` (`C¹` into `V`, `h = 0` on `[T, ∞)`) and `κ > 0`, the adjoint image
`𝒬_κ h ∈ L²(0, T; V')` of the regularized problem (`viscousAdjointDual`), with Riesz
representative `l2Rep μ (𝒬_κ h) ∈ L²(0, T; V)`, controls the test:

  `‖h(0)‖²_H + 2c ∫₀ᵀ ‖h‖²_W + κ ∫₀ᵀ ‖h‖²_V ≤ e^{4 B} κ⁻¹ ‖𝒬_κ h‖²_{L²(0, T; V')}`,

`B = ∫₀ᵀ a + (C_σ + κ C_r) T` (`LinearEvolutionData.backward_energy_le`).

The proof pairs `𝒬_κ h` with `w h`, `w(t) = exp (2 ∫₀ᵗ β)`, `β = a + C_σ + κ C_r`: integrating
by parts, `∫ w (−⟪h, ∂ₜ h⟫_H − β ‖h‖²_H) = ½ ‖h(0)‖²_H` (the weight absorbs the lower order
terms of the quasi-skewness, Gårding and coercivity inequalities, so no Grönwall argument is
needed), and `⟨𝒬_κ h, w h⟩ ≤ e^{2B} ‖𝒬_κ h‖ ‖h‖_{L²(V)}` (Young).

## Main definitions

* `PDEResLib.TimeDependent.expWeight β t = exp (2 ∫₀ᵗ β)`.
* `LinearEvolutionData.viscousAdjoint κ r`: the linear map `h ↦ l2Rep μ (𝒬_κ h)` from the tests
  to `L²(0, T; V)`.
* `LinearEvolutionData.backwardRate κ C_r = ∫₀ᵀ a + (C_σ + κ C_r) T`.

## Main results

* `LinearEvolutionData.memLp_adjointDual`, `LinearEvolutionData.memLp_viscousAdjointDual`: the
  adjoint images of tests are square integrable.
* `LinearEvolutionData.backward_energy_le`: the backward energy estimate (Theorem 1 of the design
  note `LINEAR-EVOLUTION-FRAMEWORK.md`).
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Interval

noncomputable section

namespace PDEResLib

namespace TimeDependent

/-- `|e^x − e^y| ≤ e^M |x − y|` for `x, y ≤ M`. -/
theorem abs_exp_sub_exp_le {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have h1 := Real.add_one_le_exp (y - x)
  have h2 : Real.exp y = Real.exp x * Real.exp (y - x) := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp x ≤ Real.exp M := Real.exp_le_exp.2 hx
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hxy)), abs_of_nonneg (sub_nonneg.2 hxy), h2]
  calc Real.exp x - Real.exp x * Real.exp (y - x) = Real.exp x * (1 - Real.exp (y - x)) := by
        ring
    _ ≤ Real.exp x * (x - y) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
    _ ≤ Real.exp M * (x - y) := mul_le_mul_of_nonneg_right h3 (by linarith)

/-- The exponential weight `w(t) = exp (2 ∫₀ᵗ β)`. -/
def expWeight (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (2 * ∫ s in 0..t, β s)

/-- `w(0) = 1`. -/
@[simp]
theorem expWeight_zero (β : ℝ → ℝ) : expWeight β 0 = 1 := by
  simp [expWeight]

/-- `w > 0`. -/
theorem expWeight_pos (β : ℝ → ℝ) (t : ℝ) : 0 < expWeight β t :=
  Real.exp_pos _

/-- Properties of the weight `w(t) = exp (2 ∫₀ᵗ β)` for `β ≥ 0` integrable on `(0, T)`: `w` is
absolutely continuous on `[0, T]`, `1 ≤ w ≤ exp (2 ∫₀ᵀ β)` there, and `w' = 2 β w` a.e. -/
theorem expWeight_spec {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hβ : IntervalIntegrable β volume 0 T)
    (hβ0 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ β t) :
    AbsolutelyContinuousOnInterval (expWeight β) 0 T ∧
      (∀ t ∈ Icc 0 T, 1 ≤ expWeight β t ∧ expWeight β t ≤ Real.exp (2 * ∫ s in 0..T, β s)) ∧
      ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (expWeight β) (2 * β t * expWeight β t) t := by
  have hβ0' : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ β t := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  have hmono : ∀ t ∈ Icc 0 T, 0 ≤ ∫ s in 0..t, β s ∧ ∫ s in 0..t, β s ≤ ∫ s in 0..T, β s :=
    fun t ht => ⟨intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hβ0'),
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hβ0') hβ⟩
  have hΛ : AbsolutelyContinuousOnInterval (fun t => 2 * ∫ s in 0..t, β s) 0 T :=
    (hβ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul 2
  refine ⟨hΛ.of_dist_le_mul (Real.exp_pos (2 * ∫ s in 0..T, β s)).le fun x hx y hy => ?_,
    fun t ht => ⟨Real.one_le_exp (by linarith [(hmono t ht).1]),
      Real.exp_le_exp.2 (by linarith [(hmono t ht).2])⟩, ?_⟩
  · rw [uIcc_of_le hT] at hx hy
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_exp_sub_exp_le (by linarith [(hmono x hx).2]) (by linarith [(hmono y hy).2])
  · filter_upwards [hβ.ae_hasDerivAt_integral] with t ht htI
    exact (((ht htI 0 left_mem_uIcc).const_mul 2).exp).congr_deriv (by simp [expWeight]; ring)

end TimeDependent

open TimeDependent

namespace LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-! ### Square integrability of the adjoint images -/

/-- The family `t ↦ b(t; ·, h(t)) ∈ W'` is square integrable for `h` continuous. -/
theorem memLp_gardingForm_flip {h : ℝ → V} (hc : Continuous h) :
    MemLp (fun t => (P.gardingForm t).flip (h t)) 2 P.μ := by
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 P.T))
  have hflip : AEStronglyMeasurable (fun t => (P.gardingForm t).flip) P.μ :=
    (ContinuousLinearMap.flipₗᵢ ℝ W V ℝ).continuous.comp_aestronglyMeasurable
      P.memLp_gardingForm.aestronglyMeasurable
  refine MemLp.of_le_mul (F := W →L[ℝ] V →L[ℝ] ℝ) P.memLp_gardingForm (c := S)
    (Continuous.comp_aestronglyMeasurable₂ (g := fun (L : V →L[ℝ] W →L[ℝ] ℝ) (v : V) => L v)
      (continuous_fst.clm_apply continuous_snd) hflip hc.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
  calc ‖(P.gardingForm t).flip (h t)‖ ≤ ‖(P.gardingForm t).flip‖ * ‖h t‖ :=
        ((P.gardingForm t).flip).le_opNorm (h t)
    _ ≤ S * ‖P.gardingForm t‖ := by
        rw [ContinuousLinearMap.opNorm_flip, mul_comm]
        exact mul_le_mul_of_nonneg_right (hS t (Ioo_subset_Icc_self ht))
          (norm_nonneg (P.gardingForm t))

/-- The adjoint image of a test is in `L²(0, T; W')`. -/
theorem memLp_adjointDual {h : ℝ → V} (hh : h ∈ backwardTests V P.T) :
    MemLp (P.adjointDual h) 2 P.μ := by
  have hc : Continuous h := (differentiable_of_mem_backwardTests hh).continuous
  have hd := continuous_deriv_of_mem_backwardTests hh
  have h1 : MemLp (fun t => (innerSL ℝ (P.ι (deriv h t))).comp P.incWH) 2 P.μ :=
    memLp_of_continuousOn_Icc (((innerSL ℝ).continuous.comp (P.ι.continuous.comp hd)).clm_comp
      continuous_const).continuousOn
  have h2 : MemLp (fun t => (P.skewForm (h t)).comp P.incWH) 2 P.μ :=
    memLp_of_continuousOn_Icc ((P.skewForm.continuous.comp hc).clm_comp
      continuous_const).continuousOn
  exact MemLp.add (ε := StrongDual ℝ W) (MemLp.sub (E := StrongDual ℝ W)
    (MemLp.neg (E := StrongDual ℝ W) h1) h2) (P.memLp_gardingForm_flip hc)

/-- The adjoint image of a test for the regularized problem is in `L²(0, T; V')`. -/
theorem memLp_viscousAdjointDual (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) {h : ℝ → V}
    (hh : h ∈ backwardTests V P.T) : MemLp (P.viscousAdjointDual κ r h) 2 P.μ := by
  have hc : Continuous h := (differentiable_of_mem_backwardTests hh).continuous
  let L : StrongDual ℝ W →L[ℝ] StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V W ℝ).flip P.incVW
  have h1 : MemLp (fun t => (P.adjointDual h t).comp P.incVW) 2 P.μ :=
    L.comp_memLp' (P.memLp_adjointDual hh)
  have h2 : MemLp (fun t => κ • r.flip (h t)) 2 P.μ :=
    memLp_of_continuousOn_Icc ((r.flip.continuous.comp hc).const_smul κ).continuousOn
  exact MemLp.add (ε := StrongDual ℝ V) h1 h2

/-! ### The adjoint operator of the regularized problem -/

/-- The adjoint image is additive in the test. -/
theorem viscousAdjointDual_add (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) {h₁ h₂ : ℝ → V}
    (hh₁ : h₁ ∈ backwardTests V P.T) (hh₂ : h₂ ∈ backwardTests V P.T) :
    P.viscousAdjointDual κ r (h₁ + h₂) =
      P.viscousAdjointDual κ r h₁ + P.viscousAdjointDual κ r h₂ := by
  funext t
  ext v
  simp only [viscousAdjointDual_apply, Pi.add_apply, add_apply,
    deriv_add_of_mem_backwardTests hh₁ hh₂, map_add, inner_add_right]
  ring

/-- The adjoint image is homogeneous in the test. -/
theorem viscousAdjointDual_smul (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) {h : ℝ → V}
    (hh : h ∈ backwardTests V P.T) (c : ℝ) :
    P.viscousAdjointDual κ r (c • h) = c • P.viscousAdjointDual κ r h := by
  funext t
  ext v
  simp only [viscousAdjointDual_apply, Pi.smul_apply, smul_apply,
    deriv_smul_of_mem_backwardTests hh, map_smul, inner_smul_right, smul_eq_mul]
  ring

/-- The **adjoint operator** of the regularized problem, `h ↦ l2Rep μ (𝒬_κ h)`, from the tests to
`L²(0, T; V)`: `⟪u, viscousAdjoint κ r h⟫ = ∫₀ᵀ 𝒬_κ h (t) (u t)`. -/
def viscousAdjoint (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) : backwardTests V P.T →ₗ[ℝ] Lp V 2 P.μ where
  toFun h := l2Rep P.μ (P.viscousAdjointDual κ r h)
  map_add' h₁ h₂ := by
    simp only [Submodule.coe_add]
    rw [P.viscousAdjointDual_add κ r h₁.2 h₂.2,
      l2Rep_add (P.memLp_viscousAdjointDual κ r h₁.2) (P.memLp_viscousAdjointDual κ r h₂.2)]
  map_smul' c h := by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [P.viscousAdjointDual_smul κ r h.2, l2Rep_smul (P.memLp_viscousAdjointDual κ r h.2)]

/-- The adjoint operator is the Riesz representative of the adjoint image. -/
theorem viscousAdjoint_apply (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) (h : backwardTests V P.T) :
    P.viscousAdjoint κ r h = l2Rep P.μ (P.viscousAdjointDual κ r h) :=
  rfl

/-! ### The backward energy estimate -/

/-- The exponent of the backward estimate, `∫₀ᵀ a + (C_σ + κ C_r) T`. -/
def backwardRate (κ Cr : ℝ) : ℝ :=
  (∫ t in Ioo 0 P.T, P.gardingCoeff t) + (P.skewConst + κ * Cr) * P.T

/-- The Gårding coefficient `a` is integrable on `[0, T]`. -/
theorem intervalIntegrable_gardingCoeff :
    IntervalIntegrable P.gardingCoeff volume 0 P.T :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le P.T_pos.le).2 P.integrableOn_gardingCoeff

/-- `∫₀ᵀ (a + C_σ + κ C_r) = backwardRate κ C_r`. -/
theorem intervalIntegral_backwardCoeff (κ Cr : ℝ) :
    ∫ s in 0..P.T, (P.gardingCoeff s + (P.skewConst + κ * Cr)) = P.backwardRate κ Cr := by
  rw [intervalIntegral.integral_add P.intervalIntegrable_gardingCoeff intervalIntegrable_const,
    intervalIntegral_eq_setIntegral_Ioo P.T_pos.le, intervalIntegral.integral_const, smul_eq_mul,
    backwardRate]
  ring

/-- The integration by parts behind the backward estimate: with `φ = ‖h‖²_H`, `h(T) = 0` and
`w = expWeight β`, `∫₀ᵀ w (−⟪h, ∂ₜ h⟫_H − β φ) = ½ φ(0)`. -/
private theorem integral_expWeight_mul_eq {β : ℝ → ℝ} (hβ : IntervalIntegrable β volume 0 P.T)
    (hβ0 : ∀ᵐ t ∂P.μ, 0 ≤ β t) {h : ℝ → V} (hh : h ∈ backwardTests V P.T) :
    ∫ t in 0..P.T, expWeight β t * (-⟪P.ι (h t), P.ι (deriv h t)⟫ - β t * ‖P.ι (h t)‖ ^ 2) =
      ‖P.ι (h 0)‖ ^ 2 / 2 := by
  have hT := P.T_pos
  obtain ⟨hwac, -, hwd⟩ := expWeight_spec hT.le hβ hβ0
  set w := expWeight β
  set φ : ℝ → ℝ := fun t => ‖P.ι (h t)‖ ^ 2
  have hdiff := differentiable_of_mem_backwardTests hh
  have hd := continuous_deriv_of_mem_backwardTests hh
  have hφd : ∀ t, HasDerivAt φ (2 * ⟪P.ι (h t), P.ι (deriv h t)⟫) t := fun t =>
    (P.ι.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt).norm_sq
  have hφac : AbsolutelyContinuousOnInterval φ 0 P.T :=
    ContDiff.absolutelyContinuousOnInterval
      ((contDiff_norm_sq ℝ).comp (P.ι.contDiff.comp hh.1)) 0 P.T
  have hφT : φ P.T = 0 := by simp [φ, hh.2 P.T le_rfl]
  have hwc : ContinuousOn w (Icc 0 P.T) := by
    simpa [uIcc_of_le hT.le] using hwac.continuousOn
  have hhc : Continuous fun t => ⟪P.ι (h t), P.ι (deriv h t)⟫ :=
    (P.ι.continuous.comp hdiff.continuous).inner (P.ι.continuous.comp hd)
  have hφc : Continuous φ := (P.ι.continuous.comp hdiff.continuous).norm.pow 2
  have hIBP := hwac.integral_mul_deriv_eq_deriv_mul hφac
  simp only [hφT, mul_zero, zero_sub, expWeight_zero, one_mul, w] at hIBP
  have e1 : ∫ t in 0..P.T, w t * deriv φ t =
      ∫ t in 0..P.T, w t * (2 * ⟪P.ι (h t), P.ι (deriv h t)⟫) :=
    intervalIntegral.integral_congr fun t _ => by rw [(hφd t).deriv]
  have e2 : ∫ t in 0..P.T, deriv w t * φ t = ∫ t in 0..P.T, 2 * (β t * (w t * φ t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hwd] with t ht htI
    rw [(ht (uIoc_subset_uIcc htI)).deriv]
    ring
  have i1 : IntervalIntegrable (fun t => w t * (2 * ⟪P.ι (h t), P.ι (deriv h t)⟫)) volume 0 P.T :=
    (hwc.mul (hhc.const_mul 2).continuousOn).intervalIntegrable_of_Icc hT.le
  have i2 : IntervalIntegrable (fun t => β t * (w t * φ t)) volume 0 P.T :=
    hβ.mul_continuousOn (by rw [uIcc_of_le hT.le]; exact hwc.mul hφc.continuousOn)
  rw [e1, e2, intervalIntegral.integral_const_mul] at hIBP
  have e3 : ∫ t in 0..P.T, w t * (-⟪P.ι (h t), P.ι (deriv h t)⟫ - β t * φ t) =
      -(1 / 2) * (∫ t in 0..P.T, w t * (2 * ⟪P.ι (h t), P.ι (deriv h t)⟫)) -
        ∫ t in 0..P.T, β t * (w t * φ t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i1.const_mul _) i2]
    exact intervalIntegral.integral_congr fun t _ => by ring
  simp only [φ] at e3 hIBP
  rw [e3, hIBP]
  ring

/-- **The backward energy estimate** (Theorem 1). For `κ > 0`, a form `r` on `V` with
`r(v, v) ≥ ‖v‖²_V − C_r ‖v‖²_H` (`C_r ≥ 0`) and a backward test `h`,

  `‖h(0)‖²_H + 2c ∫₀ᵀ ‖h‖²_W + κ ∫₀ᵀ ‖h‖²_V ≤ e^{4B} κ⁻¹ ‖𝒬_κ h‖²_{L²(0, T; V')}`,

`B = backwardRate κ C_r = ∫₀ᵀ a + (C_σ + κ C_r) T`, where `𝒬_κ h` is the adjoint image of `h`
(`viscousAdjointDual κ r h`), measured through its Riesz representative in `L²(0, T; V)`. -/
theorem backward_energy_le {κ Cr : ℝ} (hκ : 0 < κ) (hCr : 0 ≤ Cr) (r : V →L[ℝ] V →L[ℝ] ℝ)
    (hr : ∀ v, ‖v‖ ^ 2 - Cr * ‖P.ι v‖ ^ 2 ≤ r v v) {h : ℝ → V} (hh : h ∈ backwardTests V P.T) :
    ‖P.ι (h 0)‖ ^ 2 + 2 * P.gardingConst * (∫ t in Ioo 0 P.T, ‖P.incVW (h t)‖ ^ 2) +
        κ * (∫ t in Ioo 0 P.T, ‖h t‖ ^ 2) ≤
      Real.exp (4 * P.backwardRate κ Cr) / κ *
        ‖l2Rep P.μ (P.viscousAdjointDual κ r h)‖ ^ 2 := by
  have hT := P.T_pos
  set q := P.viscousAdjointDual κ r h
  have hq : MemLp q 2 P.μ := P.memLp_viscousAdjointDual κ r hh
  set G := l2Rep P.μ q
  set β : ℝ → ℝ := fun t => P.gardingCoeff t + (P.skewConst + κ * Cr)
  have hβi : IntervalIntegrable β volume 0 P.T :=
    P.intervalIntegrable_gardingCoeff.add intervalIntegrable_const
  have hβ0 : ∀ᵐ t ∂P.μ, 0 ≤ β t := P.gardingCoeff_nonneg.mono fun t ht =>
    add_nonneg ht (add_nonneg P.skewConst_nonneg (mul_nonneg hκ.le hCr))
  have hB : ∫ s in 0..P.T, β s = P.backwardRate κ Cr := P.intervalIntegral_backwardCoeff κ Cr
  obtain ⟨hwac, hwb, -⟩ := expWeight_spec hT.le hβi hβ0
  set w := expWeight β
  set E := Real.exp (4 * P.backwardRate κ Cr)
  have hE : 0 < E := Real.exp_pos _
  have hwE : ∀ t ∈ Icc 0 P.T, w t ^ 2 ≤ E := fun t ht => by
    have h1 := (hwb t ht).2
    have h0 : 0 ≤ w t := (expWeight_pos β t).le
    calc w t ^ 2 ≤ Real.exp (2 * ∫ s in 0..P.T, β s) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = Real.exp (4 * P.backwardRate κ Cr) := by
        rw [← Real.exp_nat_mul, hB]; congr 1; push_cast; ring
  have hdiff := differentiable_of_mem_backwardTests hh
  have hc : Continuous h := hdiff.continuous
  have hd := continuous_deriv_of_mem_backwardTests hh
  have hwc : ContinuousOn w (Icc 0 P.T) := by
    simpa [uIcc_of_le hT.le] using hwac.continuousOn
  -- the test function `w h ∈ L²(0, T; V)`
  have hwh : MemLp (fun t => w t • h t) 2 P.μ :=
    memLp_of_continuousOn_Icc (hwc.smul hc.continuousOn)
  set u := hwh.toLp _
  have hu : u =ᵐ[P.μ] fun t => w t • h t := hwh.coeFn_toLp
  -- `⟪u, G⟫ = ∫ w q(h)`
  have hqu : Integrable (fun t => q t (u t)) P.μ :=
    (hq.norm.integrable_mul (Lp.memLp u).norm).mono'
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).aestronglyMeasurable_comp₂ hq.aestronglyMeasurable
        (Lp.memLp u).aestronglyMeasurable) (Eventually.of_forall fun t => (q t).le_opNorm (u t))
  have hqu' : (fun t => q t (u t)) =ᵐ[P.μ] fun t => w t * q t (h t) := by
    filter_upwards [hu] with t ht
    rw [ht, map_smul, smul_eq_mul]
  have hinner : ⟪u, G⟫ = ∫ t in Ioo 0 P.T, w t * q t (h t) := by
    rw [inner_l2Rep hq u]; exact integral_congr_ae hqu'
  -- the lower bound
  set D : ℝ → ℝ := fun t => P.gardingConst * ‖P.incVW (h t)‖ ^ 2 + κ * ‖h t‖ ^ 2
  set K : ℝ → ℝ := fun t =>
    w t * (-⟪P.ι (h t), P.ι (deriv h t)⟫ - β t * ‖P.ι (h t)‖ ^ 2)
  have hlow : ∀ᵐ t ∂P.μ, K t + D t ≤ w t * q t (h t) := by
    filter_upwards [P.garding, ae_restrict_mem measurableSet_Ioo] with t hg ht
    have hq_eq := P.viscousAdjointDual_apply κ r h t (h t)
    have hs := (abs_le.1 (P.abs_skewForm_ι_self_le (h t))).2
    have hgt := hg (h t)
    rw [← ι_apply] at hgt
    have hrt := hr (h t)
    have hlb : -⟪P.ι (h t), P.ι (deriv h t)⟫ - β t * ‖P.ι (h t)‖ ^ 2 + D t ≤ q t (h t) := by
      simp only [q, D, β] at hq_eq ⊢
      rw [hq_eq]
      nlinarith [mul_le_mul_of_nonneg_left hrt hκ.le]
    have hw1 := (hwb t (Ioo_subset_Icc_self ht)).1
    have hD : 0 ≤ D t := by
      simp only [D]; have := P.gardingConst_pos; positivity
    simp only [K]
    nlinarith [mul_le_mul_of_nonneg_left hlb (by linarith : (0 : ℝ) ≤ w t),
      mul_nonneg (by linarith : (0 : ℝ) ≤ w t - 1) hD]
  have hKi : IntegrableOn K (Ioo 0 P.T) := by
    have hcont : ContinuousOn (fun t => w t * -⟪P.ι (h t), P.ι (deriv h t)⟫) (Icc 0 P.T) :=
      hwc.mul ((P.ι.continuous.comp hc).inner (P.ι.continuous.comp hd)).neg.continuousOn
    have h2 : IntegrableOn (fun t => β t * (w t * ‖P.ι (h t)‖ ^ 2)) (Ioo 0 P.T) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 hβi).mul_continuousOn_of_subset
        (hwc.mul ((P.ι.continuous.comp hc).norm.pow 2).continuousOn) measurableSet_Ioo
        isCompact_Icc Ioo_subset_Icc_self
    refine ((hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub h2).congr_fun
      (fun t _ => ?_) measurableSet_Ioo
    simp only [K, Pi.sub_apply]; ring
  have hX : IntegrableOn (fun t => ‖P.incVW (h t)‖ ^ 2) (Ioo 0 P.T) :=
    ((P.incVW.continuous.comp hc).norm.pow 2).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hN : IntegrableOn (fun t => ‖h t‖ ^ 2) (Ioo 0 P.T) :=
    (hc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hDi : IntegrableOn D (Ioo 0 P.T) := (hX.const_mul _).add (hN.const_mul _)
  have hlow' : ∫ t in Ioo 0 P.T, (K t + D t) ≤ ⟪u, G⟫ := by
    rw [hinner]
    exact integral_mono_ae (hKi.add hDi) (hqu.congr hqu') hlow
  have hKint : ∫ t in Ioo 0 P.T, K t = ‖P.ι (h 0)‖ ^ 2 / 2 := by
    rw [← intervalIntegral_eq_setIntegral_Ioo hT.le]
    exact P.integral_expWeight_mul_eq hβi hβ0 hh
  have hDint : ∫ t in Ioo 0 P.T, D t = P.gardingConst * (∫ t in Ioo 0 P.T, ‖P.incVW (h t)‖ ^ 2) +
      κ * ∫ t in Ioo 0 P.T, ‖h t‖ ^ 2 := by
    rw [integral_add (hX.const_mul _) (hN.const_mul _), integral_const_mul, integral_const_mul]
  rw [integral_add hKi hDi, hKint, hDint] at hlow'
  -- the upper bound
  have hun : ‖u‖ ^ 2 ≤ E * ∫ t in Ioo 0 P.T, ‖h t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae ?_ (hN.const_mul E) ?_
    · refine (((hwc.pow 2).mul (hc.norm.pow 2).continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).congr_fun_ae ?_
      filter_upwards [hu] with t ht
      rw [ht, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (expWeight_pos β t)]
      simp only [Pi.mul_apply, Pi.pow_apply, w]
      ring
    · filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (expWeight_pos β t), mul_pow]
      exact mul_le_mul_of_nonneg_right (hwE t (Ioo_subset_Icc_self htI)) (by positivity)
  have hup : ⟪u, G⟫ ≤ ‖u‖ * ‖G‖ := real_inner_le_norm u G
  -- Young's inequality
  set X := ∫ t in Ioo 0 P.T, ‖P.incVW (h t)‖ ^ 2
  set N := ∫ t in Ioo 0 P.T, ‖h t‖ ^ 2
  set φ0 := ‖P.ι (h 0)‖ ^ 2
  have key : E * (κ * (φ0 + 2 * P.gardingConst * X + κ * N)) ≤ E * (E * ‖G‖ ^ 2) := by
    nlinarith [sq_nonneg (κ * ‖u‖ - E * ‖G‖), mul_le_mul_of_nonneg_left (hlow'.trans hup)
      (by positivity : (0 : ℝ) ≤ 2 * κ * E), mul_le_mul_of_nonneg_left hun
      (by positivity : (0 : ℝ) ≤ κ ^ 2)]
  have key' := le_of_mul_le_mul_left key hE
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  linarith

end LinearEvolutionData

end PDEResLib

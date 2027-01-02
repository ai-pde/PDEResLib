import PDEResLib.Toolkit.PDE.LinearEvolution.Setting
import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.DualityExistence
import PDEResLib.Toolkit.ODE.AbsolutelyContinuous

/-!
# The backward energy estimate for the regularized adjoint problem

For a backward test `h` (`C¹` into `V`, `h = 0` on `[T, ∞)`) and `κ > 0`, the adjoint image
`𝒬_κ h ∈ L²(0, T; V')` of the regularized problem (`viscousAdjointDual`), with Riesz
representative `l2Rep μ (𝒬_κ h) ∈ L²(0, T; V)`, controls the test:

  `‖h(0)‖²_H + 2c ∫₀ᵀ ‖h‖²_W + κ ∫₀ᵀ ‖h‖²_V ≤ e^{4 B} κ⁻¹ ‖𝒬_κ h‖²_{L²(0, T; V')}`,

`B = ∫₀ᵀ a + (C_σ + κ C_r) T` (`LinearEvolutionData.backward_energy_le`).

The proof pairs `𝒬_κ h` with `w h`, `w(t) = exp (2 ∫₀ᵗ β)`, `β = a + C_σ + κ C_r`: since
`(w ‖h‖²_H)' = −2 w (−⟪h, ∂ₜ h⟫_H − β ‖h‖²_H)`, `∫ w (−⟪h, ∂ₜ h⟫_H − β ‖h‖²_H) = ½ ‖h(0)‖²_H`
(the weight absorbs the lower order terms of the quasi-skewness, Gårding and coercivity
inequalities, so no Grönwall argument is needed), and pointwise in time
`⟨𝒬_κ h, w h⟩ ≤ ½ κ ‖h‖²_V + ½ κ⁻¹ e^{4B} ‖𝒬_κ h‖²` (Young).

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
  simpa using (convex_Iic M).norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
    (fun _ _ ↦ Real.differentiableAt_exp) (fun z hz ↦ by simpa using hz) hy hx

/-- **Young's inequality with a weight**: `A + D + κ N² ≤ q N`, `D ≥ 0`, `1 ≤ w` and `w² ≤ E` give
`w A + D + κ N² / 2 ≤ E q² / (2 κ)`. -/
private theorem mul_add_le_of_add_le_mul {w E κ A D q N : ℝ} (hκ : 0 < κ) (hw : 1 ≤ w)
    (hwE : w ^ 2 ≤ E) (hD : 0 ≤ D) (h : A + (D + κ * N ^ 2) ≤ q * N) :
    w * A + (D + κ / 2 * N ^ 2) ≤ E / (2 * κ) * q ^ 2 := by
  have h1 : w * (q * N) ≤ κ / 2 * N ^ 2 + w ^ 2 / (2 * κ) * q ^ 2 := by
    field_simp
    linarith [sq_nonneg (w * q - κ * N)]
  have h2 : w ^ 2 / (2 * κ) * q ^ 2 ≤ E / (2 * κ) * q ^ 2 := by gcongr
  linarith [mul_le_mul_of_nonneg_left h (zero_le_one.trans hw),
    mul_nonneg (sub_nonneg.2 hw) (by positivity : 0 ≤ D + κ * N ^ 2)]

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
    fun t ht ↦ ⟨intervalIntegral.integral_nonneg_of_ae_restrict ht.1
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hβ0'),
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hβ0') hβ⟩
  have hΛ : AbsolutelyContinuousOnInterval (fun t ↦ 2 * ∫ s in 0..t, β s) 0 T :=
    (hβ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul 2
  refine ⟨hΛ.of_dist_le_mul (Real.exp_pos (2 * ∫ s in 0..T, β s)).le fun x hx y hy ↦ ?_,
    fun t ht ↦ ⟨Real.one_le_exp (by linarith [(hmono t ht).1]),
      Real.exp_le_exp.2 (by linarith [(hmono t ht).2])⟩, ?_⟩
  · rw [uIcc_of_le hT] at hx hy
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
    MemLp (fun t ↦ (P.gardingForm t).flip (h t)) 2 P.μ := by
  exact memLp_flip_apply P.memLp_gardingForm (memLp_of_continuousOn_Icc (p := ∞) hc.continuousOn)

/-- The image `−⟪·, ∂ₜ h(t)⟫_H − g(t) + b(t; ·, h(t))` of a backward test `h`, for a continuous
`g : ℝ → H'`, is in `L²(0, T; W')`. -/
theorem memLp_adjoint_of_continuous {h : ℝ → V} (hh : h ∈ backwardTests V P.T)
    {g : ℝ → StrongDual ℝ H} (hg : Continuous g) :
    MemLp (fun t ↦ -((innerSL ℝ (P.ι (deriv h t))).comp P.incWH) - (g t).comp P.incWH +
      (P.gardingForm t).flip (h t)) 2 P.μ := by
  have h1 : MemLp (fun t ↦ (innerSL ℝ (P.ι (deriv h t))).comp P.incWH) 2 P.μ :=
    memLp_of_continuousOn_Icc (((innerSL ℝ).continuous.comp (P.ι.continuous.comp
      (continuous_deriv_of_mem_backwardTests hh))).clm_comp continuous_const).continuousOn
  have h2 : MemLp (fun t ↦ (g t).comp P.incWH) 2 P.μ :=
    memLp_of_continuousOn_Icc (hg.clm_comp continuous_const).continuousOn
  exact MemLp.add (ε := StrongDual ℝ W) (MemLp.sub (E := StrongDual ℝ W)
    (MemLp.neg (E := StrongDual ℝ W) h1) h2)
    (P.memLp_gardingForm_flip (differentiable_of_mem_backwardTests hh).continuous)

/-- The adjoint image of a test is in `L²(0, T; W')`. -/
theorem memLp_adjointDual {h : ℝ → V} (hh : h ∈ backwardTests V P.T) :
    MemLp (P.adjointDual h) 2 P.μ :=
  P.memLp_adjoint_of_continuous hh
    (P.skewForm.continuous.comp (differentiable_of_mem_backwardTests hh).continuous)

/-- The adjoint image of a test for the regularized problem is in `L²(0, T; V')`. -/
theorem memLp_viscousAdjointDual (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) {h : ℝ → V}
    (hh : h ∈ backwardTests V P.T) : MemLp (P.viscousAdjointDual κ r h) 2 P.μ := by
  have hc : Continuous h := (differentiable_of_mem_backwardTests hh).continuous
  let L : StrongDual ℝ W →L[ℝ] StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V W ℝ).flip P.incVW
  have h2 : MemLp (fun t ↦ κ • r.flip (h t)) 2 P.μ :=
    memLp_of_continuousOn_Icc ((r.flip.continuous.comp hc).const_smul κ).continuousOn
  exact MemLp.add (ε := StrongDual ℝ V) (L.comp_memLp' (P.memLp_adjointDual hh)) h2

/-! ### The adjoint operator of the regularized problem -/

/-- The adjoint image is additive in the test. -/
theorem viscousAdjointDual_add (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) {h₁ h₂ : ℝ → V}
    (hh₁ : h₁ ∈ backwardTests V P.T) (hh₂ : h₂ ∈ backwardTests V P.T) :
    P.viscousAdjointDual κ r (h₁ + h₂) =
      P.viscousAdjointDual κ r h₁ + P.viscousAdjointDual κ r h₂ := by
  ext v
  simp only [viscousAdjointDual_apply, Pi.add_apply, add_apply,
    deriv_add_of_mem_backwardTests hh₁ hh₂, map_add, inner_add_right]
  ring

/-- The adjoint image is homogeneous in the test. -/
theorem viscousAdjointDual_smul (κ : ℝ) (r : V →L[ℝ] V →L[ℝ] ℝ) {h : ℝ → V}
    (hh : h ∈ backwardTests V P.T) (c : ℝ) :
    P.viscousAdjointDual κ r (c • h) = c • P.viscousAdjointDual κ r h := by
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
    rw [P.viscousAdjointDual_add κ r h₁.property h₂.property,
      l2Rep_add (P.memLp_viscousAdjointDual κ r h₁.property)
      (P.memLp_viscousAdjointDual κ r h₂.property)]
  map_smul' c h := by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    rw [P.viscousAdjointDual_smul κ r h.property,
      l2Rep_smul (P.memLp_viscousAdjointDual κ r h.property)]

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
  obtain ⟨hwac, -, hwd⟩ := expWeight_spec P.T_pos.le hβ hβ0
  have hφac : AbsolutelyContinuousOnInterval (fun t ↦ ‖P.ι (h t)‖ ^ 2) 0 P.T :=
    ContDiff.absolutelyContinuousOnInterval
      ((contDiff_norm_sq ℝ).comp (P.ι.contDiff.comp hh.1)) 0 P.T
  have e := (hwac.fun_mul hφac).integral_deriv_eq_sub
  rw [hh.2 P.T le_rfl, map_zero, norm_zero, expWeight_zero] at e
  rw [intervalIntegral.integral_congr_ae (g := fun t ↦
    -(1 / 2) * deriv (fun t ↦ expWeight β t * ‖P.ι (h t)‖ ^ 2) t),
    intervalIntegral.integral_const_mul, e]
  · ring
  filter_upwards [hwd] with t ht htI
  have hφd : HasDerivAt (fun t ↦ ‖P.ι (h t)‖ ^ 2) (2 * ⟪P.ι (h t), P.ι (deriv h t)⟫) t :=
    (P.ι.hasFDerivAt.comp_hasDerivAt t
      (differentiable_of_mem_backwardTests hh t).hasDerivAt).norm_sq
  rw [((ht (uIoc_subset_uIcc htI)).fun_mul hφd).deriv]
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
  have hc0 := P.gardingConst_pos
  have hq := P.memLp_viscousAdjointDual κ r hh
  rw [norm_l2Rep_sq hq]
  set q := P.viscousAdjointDual κ r h
  set β : ℝ → ℝ := fun t ↦ P.gardingCoeff t + (P.skewConst + κ * Cr)
  have hβi : IntervalIntegrable β volume 0 P.T :=
    P.intervalIntegrable_gardingCoeff.add intervalIntegrable_const
  have hβ0 : ∀ᵐ t ∂P.μ, 0 ≤ β t := P.gardingCoeff_nonneg.mono fun t ht ↦
    add_nonneg ht (add_nonneg P.skewConst_nonneg (mul_nonneg hκ.le hCr))
  obtain ⟨hwac, hwb, -⟩ := expWeight_spec hT.le hβi hβ0
  set w := expWeight β
  set E := Real.exp (4 * P.backwardRate κ Cr)
  have hwE : ∀ t ∈ Icc 0 P.T, w t ^ 2 ≤ E := fun t ht ↦
    (pow_le_pow_left₀ (expWeight_pos β t).le (hwb t ht).2 2).trans_eq (by
      rw [P.intervalIntegral_backwardCoeff, ← Real.exp_natCast_mul]; congr 1; ring)
  have hc : Continuous h := (differentiable_of_mem_backwardTests hh).continuous
  set K : ℝ → ℝ := fun t ↦
    w t * (-⟪P.ι (h t), P.ι (deriv h t)⟫ - β t * ‖P.ι (h t)‖ ^ 2)
  have hKi : IntervalIntegrable K volume 0 P.T := by
    have h1 : Continuous fun t ↦ -⟪P.ι (h t), P.ι (deriv h t)⟫ :=
      ((P.ι.continuous.comp hc).inner
        (P.ι.continuous.comp (continuous_deriv_of_mem_backwardTests hh))).neg
    have h2 : Continuous fun t ↦ ‖P.ι (h t)‖ ^ 2 := (P.ι.continuous.comp hc).norm.pow 2
    exact ((h1.intervalIntegrable _ _).sub (hβi.mul_continuousOn h2.continuousOn)).continuousOn_mul
      hwac.continuousOn
  -- the weak form tested with `w h`, and Young's inequality
  have hlow : ∀ᵐ t ∂P.μ, K t + (P.gardingConst * ‖P.incVW (h t)‖ ^ 2 + κ / 2 * ‖h t‖ ^ 2) ≤
      E / (2 * κ) * ‖q t‖ ^ 2 := by
    filter_upwards [P.garding, ae_restrict_mem measurableSet_Ioo] with t hg ht
    have hs := (abs_le.1 (P.abs_skewForm_ι_self_le (h t))).2
    have hgt := hg (h t)
    rw [← ι_apply] at hgt
    have hlb : -⟪P.ι (h t), P.ι (deriv h t)⟫ - β t * ‖P.ι (h t)‖ ^ 2 +
        (P.gardingConst * ‖P.incVW (h t)‖ ^ 2 + κ * ‖h t‖ ^ 2) ≤ ‖q t‖ * ‖h t‖ := by
      refine le_trans ?_ ((le_abs_self _).trans ((q t).le_opNorm (h t)))
      rw [P.viscousAdjointDual_apply κ r h t (h t)]
      linarith [mul_le_mul_of_nonneg_left (hr (h t)) hκ.le]
    exact mul_add_le_of_add_le_mul hκ (hwb t (Ioo_subset_Icc_self ht)).1
      (hwE t (Ioo_subset_Icc_self ht)) (by positivity) hlb
  have hX : IntervalIntegrable (fun t ↦ ‖P.incVW (h t)‖ ^ 2) volume 0 P.T :=
    ((P.incVW.continuous.comp hc).norm.pow 2).intervalIntegrable 0 P.T
  have hN : IntervalIntegrable (fun t ↦ ‖h t‖ ^ 2) volume 0 P.T :=
    (hc.norm.pow 2).intervalIntegrable 0 P.T
  have key := intervalIntegral.integral_mono_ae_restrict hT.le
    (hKi.add ((hX.const_mul P.gardingConst).add (hN.const_mul (κ / 2))))
    ((intervalIntegrable_norm_sq hT.le hq).const_mul (E / (2 * κ)))
    (by rwa [← restrict_Ioo_eq_restrict_Icc])
  rw [intervalIntegral.integral_add hKi ((hX.const_mul _).add (hN.const_mul _)),
    intervalIntegral.integral_add (hX.const_mul _) (hN.const_mul _),
    P.integral_expWeight_mul_eq hβi hβ0 hh] at key
  simp only [intervalIntegral_eq_setIntegral_Ioo hT.le, integral_const_mul] at key
  have e : E / κ = 2 * (E / (2 * κ)) := by field_simp
  rw [e]
  linarith

end LinearEvolutionData

end PDEResLib

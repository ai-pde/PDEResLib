import PDE.FunctionSpaces.SobolevSpace.ChainRuleLipschitz
import PDE.FunctionSpaces.SobolevSpace.HkSpaces
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Sign

/-!
# Positive and negative parts, and absolute values, of Sobolev functions

For `u ∈ W^{1,p}(U)` (`1 ≤ p ≤ ∞`), the functions `u⁺ = max(u,0)`,
`u⁻ = max(−u,0)` and `|u|` lie in `W^{1,p}(U)` with
`Du⁺ = 1_{u>0} Du`, `Du⁻ = −1_{u<0} Du`, `D|u| = sgn(u) Du` a.e., and `Du = 0` a.e. on `{u = 0}`
(Evans §5.10, Problem 18).

The positive part is approximated by the `C¹` functions
`F_ε(z) = ∫_0^z t⁺/√(t² + ε²) dt`, i.e. `F_ε(z) = √(z² + ε²) − ε` for `z ≥ 0` and `F_ε(z) = 0`
for `z ≤ 0`, with `|F_ε'| ≤ 1`, `|F_ε(z) − z⁺| ≤ ε` and `F_ε'(z) → 1_{z>0}`. The Sobolev chain
rule (`ChainRuleLipschitz.lean`) gives `∫_U F_ε(u) ∂ᵢψ = −∫_U F_ε'(u) ∂ᵢu ψ`, and dominated
convergence identifies the limit.

Main declarations: `posPartClass_mem_WkpU`, `weakDeriv_posPartClass_ae`,
`negPartClass_mem_WkpU`, `weakDeriv_negPartClass_ae`, `absClass_mem_WkpU`,
`weakDeriv_absClass_ae`, `weakDeriv_eq_zero_of_eq_zero_ae`.
-/

open MeasureTheory ENNReal Filter Topology

namespace Sobolev

/-! ## The approximating functions `F_ε` -/

/-- `F_ε'(t) = t⁺ / √(t² + ε²)`. -/
noncomputable def posApproxDeriv (ε t : ℝ) : ℝ := max t 0 / Real.sqrt (t ^ 2 + ε ^ 2)

/-- `F_ε(z) = ∫_0^z t⁺ / √(t² + ε²) dt`. -/
noncomputable def posApprox (ε z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, posApproxDeriv ε t

theorem sqrt_sq_add_sq_pos {ε t : ℝ} (hε : ε ≠ 0) : 0 < Real.sqrt (t ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

theorem continuous_posApproxDeriv {ε : ℝ} (hε : ε ≠ 0) : Continuous (posApproxDeriv ε) := by
  unfold posApproxDeriv
  refine (continuous_id.max continuous_const).div
    (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)) fun t ↦ ?_
  exact (sqrt_sq_add_sq_pos hε).ne'

theorem posApproxDeriv_nonneg {ε : ℝ} (t : ℝ) : 0 ≤ posApproxDeriv ε t :=
  div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)

theorem posApproxDeriv_le_one {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : posApproxDeriv ε t ≤ 1 := by
  unfold posApproxDeriv
  rw [div_le_one (sqrt_sq_add_sq_pos hε)]
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_right ht]; exact Real.sqrt_nonneg _
  · rw [max_eq_left ht.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

theorem abs_posApproxDeriv_le_one {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : |posApproxDeriv ε t| ≤ 1 := by
  rw [abs_of_nonneg (posApproxDeriv_nonneg t)]
  exact posApproxDeriv_le_one hε t

theorem posApproxDeriv_of_nonpos {ε t : ℝ} (ht : t ≤ 0) : posApproxDeriv ε t = 0 := by
  unfold posApproxDeriv
  rw [max_eq_right ht, zero_div]

theorem hasDerivAt_posApprox {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    HasDerivAt (posApprox ε) (posApproxDeriv ε z) z := by
  have hc := continuous_posApproxDeriv hε
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem deriv_posApprox {ε : ℝ} (hε : ε ≠ 0) : deriv (posApprox ε) = posApproxDeriv ε :=
  funext fun z ↦ (hasDerivAt_posApprox hε z).deriv

theorem contDiff_posApprox {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ 1 (posApprox ε) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun z ↦ (hasDerivAt_posApprox hε z).differentiableAt,
    by rw [deriv_posApprox hε]; exact continuous_posApproxDeriv hε⟩

theorem abs_deriv_posApprox_le_one {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) : |deriv (posApprox ε) s| ≤ 1 := by
  rw [deriv_posApprox hε]; exact abs_posApproxDeriv_le_one hε s

theorem posApprox_of_nonpos {ε z : ℝ} (hz : z ≤ 0) : posApprox ε z = 0 := by
  unfold posApprox
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_]
  · simp
  · rw [Set.uIcc_of_ge hz] at ht
    exact posApproxDeriv_of_nonpos ht.2

theorem hasDerivAt_sqrt_sq_add {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 + ε ^ 2)) (t / Real.sqrt (t ^ 2 + ε ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * t) t := by
    have := ((hasDerivAt_pow 2 t).add_const (ε ^ 2))
    simpa using this
  have h2 := Real.hasDerivAt_sqrt (x := t ^ 2 + ε ^ 2) (by positivity)
  have h3 : HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 + ε ^ 2))
      (1 / (2 * Real.sqrt (t ^ 2 + ε ^ 2)) * (2 * t)) t := h2.comp t h1
  refine h3.congr_deriv ?_
  rw [div_mul_eq_mul_div, one_mul, mul_div_mul_left _ _ (two_ne_zero)]

theorem posApprox_of_nonneg {ε z : ℝ} (hε : ε ≠ 0) (hz : 0 ≤ z) :
    posApprox ε z = Real.sqrt (z ^ 2 + ε ^ 2) - |ε| := by
  unfold posApprox
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ Real.sqrt (t ^ 2 + ε ^ 2)) (f' := fun t ↦ t / Real.sqrt (t ^ 2 + ε ^ 2))
    (a := 0) (b := z) (fun t _ ↦ hasDerivAt_sqrt_sq_add hε t)
    ((continuous_id.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
      fun t ↦ (sqrt_sq_add_sq_pos hε).ne').intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr (g := fun t ↦ t / Real.sqrt (t ^ 2 + ε ^ 2)) fun t ht ↦ ?_, h]
  · simp [Real.sqrt_sq_eq_abs]
  · rw [Set.uIcc_of_le hz] at ht
    unfold posApproxDeriv
    rw [max_eq_left ht.1]

theorem posApprox_nonneg {ε z : ℝ} (hε : ε ≠ 0) : 0 ≤ posApprox ε z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [posApprox_of_nonpos hz]
  · rw [posApprox_of_nonneg hε hz.le, sub_nonneg, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])

theorem posApprox_le_posPart {ε z : ℝ} (hε : ε ≠ 0) : posApprox ε z ≤ max z 0 := by
  rcases le_or_gt z 0 with hz | hz
  · rw [posApprox_of_nonpos hz, max_eq_right hz]
  · rw [posApprox_of_nonneg hε hz.le, max_eq_left hz.le, sub_le_iff_le_add]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg ε, sq_abs ε]

theorem abs_posApprox_sub_posPart_le {ε z : ℝ} (hε : ε ≠ 0) :
    |posApprox ε z - max z 0| ≤ |ε| := by
  rcases le_or_gt z 0 with hz | hz
  · rw [posApprox_of_nonpos hz, max_eq_right hz, sub_zero, abs_zero]; exact abs_nonneg _
  · rw [posApprox_of_nonneg hε hz.le, max_eq_left hz.le, abs_le]
    constructor
    · have : z ≤ Real.sqrt (z ^ 2 + ε ^ 2) := by
        rw [← Real.sqrt_sq hz.le]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε, Real.sq_sqrt (sq_nonneg z)])
      have hz' : Real.sqrt (z ^ 2) = z := Real.sqrt_sq hz.le
      nlinarith [Real.sqrt_le_sqrt (show z ^ 2 ≤ z ^ 2 + ε ^ 2 by nlinarith [sq_nonneg ε])]
    · have : Real.sqrt (z ^ 2 + ε ^ 2) ≤ z + |ε| := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [abs_nonneg ε, sq_abs ε]
      linarith [abs_nonneg ε]

/-- Pointwise convergence of `F_{εₙ}(z) → z⁺` along `εₙ = 1/(n+1)`. -/
theorem tendsto_posApprox (z : ℝ) :
    Tendsto (fun n : ℕ ↦ posApprox (1 / ((n : ℝ) + 1)) z) atTop (𝓝 (max z 0)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hε : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_posApprox_sub_posPart_le hε) ?_
  rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hδ] at hN
  nlinarith

/-- Pointwise convergence of `F_{εₙ}'(t) → 1_{t>0}`. -/
theorem tendsto_posApproxDeriv (t : ℝ) :
    Tendsto (fun n : ℕ ↦ posApproxDeriv (1 / ((n : ℝ) + 1)) t) atTop
      (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ite_eq_right (not_lt.mpr ht)]
    exact tendsto_const_nhds.congr fun n ↦ (posApproxDeriv_of_nonpos ht).symm
  · rw [ite_eq_left ht]
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop
        (𝓝 (Real.sqrt (t ^ 2 + 0 ^ 2))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (hlim.pow 2))
    have h2 : Real.sqrt (t ^ 2 + 0 ^ 2) = t := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq ht.le]
    rw [h2] at h1
    have h3 := (tendsto_const_nhds (x := t)).div h1 ht.ne'
    rw [div_self ht.ne'] at h3
    refine h3.congr fun n ↦ ?_
    simp only [Pi.div_apply, posApproxDeriv, max_eq_left ht.le]

/-! ## Sobolev functions: the positive part -/

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

theorem aestronglyMeasurable_indicator_pos {μ : Measure (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ if 0 < u x then (1 : ℝ) else 0) μ := by
  have hm : Measurable (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  exact (hm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable

theorem abs_indicator_pos_le_one (t : ℝ) : |if 0 < t then (1 : ℝ) else 0| ≤ 1 := by
  split_ifs <;> simp

theorem abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ 1 * |a - b| := by
  rw [one_mul]; exact abs_max_sub_max_le_abs a b 0

set_option maxHeartbeats 800000 in
/-- **Weak derivative of the positive part (defining identity)**: for `u ∈ W^{1,p}(U)`,
`∫_U u⁺ ∂ᵢψ = −∫_U 1_{u>0} ∂ᵢu ψ` for every test function `ψ ∈ C_c^∞(U)`. -/
theorem integral_posPart_mul_fderiv_eq {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U) :
    ∫ x, max ((u : (Fin d → ℝ) → ℝ) x) 0 * fderiv ℝ ψ x (Pi.single i 1) ∂(μU d U)
      = -∫ x, (if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x * ψ x ∂(μU d U) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨hψc, hψU, hψs⟩ := id hψ
  have hψcont : Continuous ψ := hψs.continuous
  set uf : (Fin d → ℝ) → ℝ := (u : (Fin d → ℝ) → ℝ) with huf
  set g : (Fin d → ℝ) →ₘ[μU d U] ℝ := WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) with hg
  set Dψ : (Fin d → ℝ) → ℝ := fun x ↦ fderiv ℝ ψ x (Pi.single i 1) with hDψ
  have hDψ_mem : Dψ ∈ Cc_inftyU d U := fderiv_single_mem_Cc_inftyU hψ i
  have hDψcont : Continuous Dψ := hDψ_mem.2.2.continuous
  have hu_mem : MemLp uf p (μU d U) := WkpU.memLp u
  have hg_mem : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U) := WkpU.weakDeriv_memLp u 1 le_rfl _
  have hu_loc : LocallyIntegrableOn uf U volume := locallyIntegrableOn_of_memLp hU hp1 hu_mem
  have hg_loc : LocallyIntegrableOn (g : (Fin d → ℝ) → ℝ) U volume :=
    locallyIntegrableOn_of_memLp hU hp1 hg_mem
  have hεne : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := fun n ↦ by positivity
  -- the chain rule for `F_ε`
  have hid : ∀ n : ℕ, ∫ x, posApprox (1 / ((n : ℝ) + 1)) (uf x) * Dψ x ∂(μU d U)
      = -∫ x, posApproxDeriv (1 / ((n : ℝ) + 1)) (uf x) * g x * ψ x ∂(μU d U) := by
    intro n
    have h := integral_comp_mul_fderiv_eq u (contDiff_posApprox (hεne n))
      (abs_deriv_posApprox_le_one (hεne n)) i hψ
    rw [deriv_posApprox (hεne n)] at h
    exact h
  -- integrable dominating functions
  have hbound1 : Integrable (fun x ↦ |uf x| * |Dψ x|) (μU d U) := by
    have := (integrable_mul_of_locallyIntegrableOn hu_loc hDψcont hDψ_mem.1 hDψ_mem.2.1).norm
    simpa [Real.norm_eq_abs, abs_mul] using this
  have hbound2 : Integrable (fun x ↦ |(g : (Fin d → ℝ) → ℝ) x| * |ψ x|) (μU d U) := by
    have := (integrable_mul_of_locallyIntegrableOn hg_loc hψcont hψc hψU).norm
    simpa [Real.norm_eq_abs, abs_mul] using this
  -- LHS limit
  have hLHS : Tendsto (fun n : ℕ ↦ ∫ x, posApprox (1 / ((n : ℝ) + 1)) (uf x) * Dψ x ∂(μU d U))
      atTop (𝓝 (∫ x, max (uf x) 0 * Dψ x ∂(μU d U))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |uf x| * |Dψ x|) ?_ hbound1 ?_ ?_
    · intro n
      exact ((contDiff_posApprox (hεne n)).continuous.comp_aestronglyMeasurable hu_mem.aestronglyMeasurable).mul
        hDψcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (posApprox_nonneg (hεne n))]
      exact (posApprox_le_posPart (hεne n)).trans (max_le (le_abs_self _) (abs_nonneg _))
    · refine ae_of_all _ fun x ↦ ?_
      exact (tendsto_posApprox (uf x)).mul tendsto_const_nhds
  -- RHS limit
  have hRHS : Tendsto (fun n : ℕ ↦
      ∫ x, posApproxDeriv (1 / ((n : ℝ) + 1)) (uf x) * g x * ψ x ∂(μU d U)) atTop
      (𝓝 (∫ x, (if 0 < uf x then (1 : ℝ) else 0) * g x * ψ x ∂(μU d U))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |(g : (Fin d → ℝ) → ℝ) x| * |ψ x|) ?_ hbound2 ?_ ?_
    · intro n
      exact (((continuous_posApproxDeriv (hεne n)).comp_aestronglyMeasurable hu_mem.aestronglyMeasurable).mul
        hg_mem.aestronglyMeasurable).mul hψcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := abs_posApproxDeriv_le_one (hεne n) (uf x)
      calc |posApproxDeriv (1 / ((n : ℝ) + 1)) (uf x)| * |g x| * |ψ x|
          ≤ 1 * |g x| * |ψ x| := by gcongr
        _ = |g x| * |ψ x| := by ring
    · refine ae_of_all _ fun x ↦ ?_
      exact ((tendsto_posApproxDeriv (uf x)).mul tendsto_const_nhds).mul tendsto_const_nhds
  exact tendsto_nhds_unique hLHS (hRHS.neg.congr fun n ↦ (hid n).symm)

/-- The positive part `u⁺ = max(u, 0)` of an `L¹_loc(U)` class. -/
noncomputable def posPartClass (hU : IsOpen U) (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  compClass hU (continuous_id.max continuous_const) abs_max_zero_sub_le u

theorem posPartClass_coe (hU : IsOpen U) (u : Lp_locU d 1 U) :
    ((posPartClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ max ((u : (Fin d → ℝ) → ℝ) x) 0 :=
  compClass_coe hU _ _ u

/-- The class `1_{u>0} · g`. -/
noncomputable def indicatorPosMulClass (hU : IsOpen U) (u g : Lp_locU d 1 U) : Lp_locU d 1 U :=
  Lp_locU.ofLocallyIntegrableOn hU
    (locallyIntegrableOn_mul_of_bounded hU
      (aestronglyMeasurable_indicator_pos (u : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable)
      (fun x ↦ abs_indicator_pos_le_one _) (LplocLocallyIntegU d 1 le_rfl U hU g.2))

theorem indicatorPosMulClass_coe (hU : IsOpen U) (u g : Lp_locU d 1 U) :
    ((indicatorPosMulClass hU u g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ (if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
        (g : (Fin d → ℝ) → ℝ) x :=
  Lp_locU.ofLocallyIntegrableOn_coe hU _

theorem memLp_posPartClass (hU : IsOpen U) {p : ℝ≥0∞} (u : Lp_locU d 1 U)
    (hu : MemLp (u : (Fin d → ℝ) → ℝ) p (μU d U)) :
    MemLp ((posPartClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ) p (μU d U) := by
  refine (memLp_congr_ae (posPartClass_coe hU u)).mpr ?_
  refine MemLp.mono' hu.norm ((continuous_id.max continuous_const).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem memLp_indicatorPosMulClass (hU : IsOpen U) {p : ℝ≥0∞} (u g : Lp_locU d 1 U)
    (hg : MemLp (g : (Fin d → ℝ) → ℝ) p (μU d U)) :
    MemLp ((indicatorPosMulClass hU u g : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      p (μU d U) := by
  refine (memLp_congr_ae (indicatorPosMulClass_coe hU u g)).mpr ?_
  refine MemLp.mono' hg.norm
    ((aestronglyMeasurable_indicator_pos
      (u : (Fin d → ℝ) →ₘ[μU d U] ℝ).aestronglyMeasurable).mul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  calc |if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0| * |(g : (Fin d → ℝ) → ℝ) x|
      ≤ 1 * |(g : (Fin d → ℝ) → ℝ) x| :=
        mul_le_mul_of_nonneg_right (abs_indicator_pos_le_one _) (abs_nonneg _)
    _ = |(g : (Fin d → ℝ) → ℝ) x| := one_mul _

/-- **Weak derivative of the positive part, class form**: `∂ᵢ(u⁺) = 1_{u>0} ∂ᵢu` weakly. -/
theorem isWeakMultiDerivU_posPartClass {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (s : Fin 1 → Fin d) :
    IsWeakMultiDerivU U s (posPartClass hU u.val)
      (indicatorPosMulClass hU u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ ↦ s 0))) := by
  have hs : (fun _ : Fin 1 ↦ s 0) = s := funext fun j ↦ by rw [Subsingleton.elim j 0]
  rw [← hs, isWeakMultiDerivU_fin_one_iff]
  intro ψ hψ
  have h := integral_posPart_mul_fderiv_eq u (s 0) hψ
  have hl : ∫ x in U, (posPartClass hU u.val : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ ψ x (Pi.single (s 0) 1)
      = ∫ x, max ((u : (Fin d → ℝ) → ℝ) x) 0 * fderiv ℝ ψ x (Pi.single (s 0) 1) ∂(μU d U) := by
    refine integral_congr_ae ((posPartClass_coe hU u.val).mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  rw [hl, h]
  congr 1
  refine (integral_congr_ae ((indicatorPosMulClass_coe hU u.val
    (WkpU.weakDerivClass u 1 le_rfl (fun _ ↦ s 0))).mono fun x hx ↦ ?_)).symm
  have hx' := congrArg (fun t ↦ t * ψ x) hx
  exact hx'

/-- **`u⁺ ∈ W^{1,p}(U)`.** -/
theorem posPartClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) :
    posPartClass hU u.val ∈ WkpU d 1 p U hU := by
  refine ⟨memLp_posPartClass hU u.val (WkpU.memLp u), fun n hn s ↦ ?_⟩
  have hn1 : n = 1 := le_antisymm hn ((PNat.coe_le_coe 1 n).mp n.pos)
  subst hn1
  let g := indicatorPosMulClass hU u.val (WkpU.weakDerivClass u 1 le_rfl (fun _ ↦ s 0))
  have hw : IsWeakMultiDerivU U s (posPartClass hU u.val) g :=
    isWeakMultiDerivU_posPartClass u s
  refine ⟨⟨g, hw⟩, (memLp_congr_ae (WeakmultiderivU_unique hU s _ ⟨g, hw⟩ g hw)).mpr ?_⟩
  exact memLp_indicatorPosMulClass hU u.val _ (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ ↦ s 0))

/-- **`Du⁺ = 1_{u>0} Du` a.e.** -/
theorem weakDeriv_posPartClass_ae {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ : WkpU d 1 p U hU)
        1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ (if 0 < (u : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x := by
  have hw := isWeakMultiDerivU_posPartClass u (fun _ ↦ i)
  set v : WkpU d 1 p U hU := ⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ with hv
  have h1 := WeakmultiderivU_unique hU (fun _ ↦ i) v.val (WkpU.hasWeakDeriv v 1 le_rfl _) _ hw
  exact h1.trans (indicatorPosMulClass_coe hU u.val _)

/-! ## Negative part, absolute value, and the zero set -/

/-- The weak derivative is additive under subtraction. -/
theorem WkpU.weakDeriv_sub {hU : IsOpen U} {k : ℕ} {p : ℝ≥0∞} (f g : WkpU d k p U hU)
    (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ((WkpU.weakDeriv (f - g) n hn s) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x ↦ (WkpU.weakDeriv f n hn s : (Fin d → ℝ) → ℝ) x
        - (WkpU.weakDeriv g n hn s : (Fin d → ℝ) → ℝ) x := by
  have h1 : f - g = f + (-1 : ℝ) • g := by module
  rw [h1]
  filter_upwards [WkpU.weakDeriv_add f ((-1 : ℝ) • g) n hn s,
    WkpU.weakDeriv_smul (-1 : ℝ) g n hn s] with x hx1 hx2
  rw [hx1, hx2]
  simp [sub_eq_add_neg]

/-- The negative part `u⁻ = max(−u, 0)` of an `L¹_loc(U)` class. -/
noncomputable def negPartClass (hU : IsOpen U) (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  posPartClass hU (-u)

theorem negPartClass_coe (hU : IsOpen U) (u : Lp_locU d 1 U) :
    ((negPartClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ max (-(u : (Fin d → ℝ) → ℝ) x) 0 := by
  filter_upwards [posPartClass_coe hU (-u),
    AEEqFun.coeFn_neg (u : (Fin d → ℝ) →ₘ[μU d U] ℝ)] with x h1 h2
  rw [negPartClass, h1]
  change max ((-(u : (Fin d → ℝ) →ₘ[μU d U] ℝ)) x) 0 = _
  rw [h2, Pi.neg_apply]

/-- **`u⁻ ∈ W^{1,p}(U)`.** -/
theorem negPartClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) :
    negPartClass hU u.val ∈ WkpU d 1 p U hU :=
  posPartClass_mem_WkpU (-u)

/-- **`Du⁻ = −1_{u<0} Du` a.e.** -/
theorem weakDeriv_negPartClass_ae {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ : WkpU d 1 p U hU)
        1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ (if (u : (Fin d → ℝ) → ℝ) x < 0 then (-1 : ℝ) else 0) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x := by
  have h1 := weakDeriv_posPartClass_ae (-u) i
  have hneg : -u = (-1 : ℝ) • u := (neg_one_smul ℝ u).symm
  have h2 := WkpU.weakDeriv_smul (-1 : ℝ) u 1 le_rfl (fun _ ↦ i)
  rw [← hneg] at h2
  filter_upwards [h1, h2, WkpU.coeFn_smul (-1 : ℝ) u] with x hx1 hx2 hx3
  rw [← hneg] at hx3
  have hx1' : (WkpU.weakDeriv (⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ :
      WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x
      = (if 0 < ((-u : WkpU d 1 p U hU) : (Fin d → ℝ) → ℝ) x then (1 : ℝ) else 0) *
        (WkpU.weakDeriv (-u) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x := hx1
  rw [hx1', hx2, hx3]
  simp only [smul_eq_mul, neg_one_mul, neg_pos]
  split_ifs <;> ring

/-- The absolute value `|u| = u⁺ + u⁻` of an `L¹_loc(U)` class. -/
noncomputable def absClass (hU : IsOpen U) (u : Lp_locU d 1 U) : Lp_locU d 1 U :=
  posPartClass hU u + negPartClass hU u

theorem absClass_coe (hU : IsOpen U) (u : Lp_locU d 1 U) :
    ((absClass hU u : (Fin d → ℝ) →ₘ[μU d U] ℝ) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ |(u : (Fin d → ℝ) → ℝ) x| := by
  filter_upwards [AEEqFun.coeFn_add (posPartClass hU u).1 (negPartClass hU u).1,
    posPartClass_coe hU u, negPartClass_coe hU u] with x hadd h1 h2
  change ((posPartClass hU u).1 + (negPartClass hU u).1 : (Fin d → ℝ) →ₘ[μU d U] ℝ) x = _
  rw [hadd, Pi.add_apply, h1, h2]
  exact max_zero_add_max_neg_zero_eq_abs_self _

/-- **`|u| ∈ W^{1,p}(U)`.** -/
theorem absClass_mem_WkpU {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) :
    absClass hU u.val ∈ WkpU d 1 p U hU :=
  Submodule.add_mem _ (posPartClass_mem_WkpU u) (negPartClass_mem_WkpU u)

/-- **`D|u| = sgn(u) Du` a.e.** (with `sgn 0 = 0`). -/
theorem weakDeriv_absClass_ae {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    (WkpU.weakDeriv (⟨absClass hU u.val, absClass_mem_WkpU u⟩ : WkpU d 1 p U hU)
        1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] fun x ↦ Real.sign ((u : (Fin d → ℝ) → ℝ) x) *
          (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x := by
  set P : WkpU d 1 p U hU := ⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ with hP
  set N : WkpU d 1 p U hU := ⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ with hN
  have hsum : (⟨absClass hU u.val, absClass_mem_WkpU u⟩ : WkpU d 1 p U hU) = P + N := rfl
  rw [hsum]
  filter_upwards [WkpU.weakDeriv_add P N 1 le_rfl (fun _ ↦ i),
    weakDeriv_posPartClass_ae u i, weakDeriv_negPartClass_ae u i] with x h1 h2 h3
  rw [h1]
  have h2' : (WkpU.weakDeriv P 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x = _ := h2
  have h3' : (WkpU.weakDeriv N 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x = _ := h3
  rw [h2', h3']
  unfold Real.sign
  split_ifs <;> first | (exfalso; linarith) | ring

/-- `u = u⁺ − u⁻` as elements of `W^{1,p}(U)`. -/
theorem posPart_sub_negPart_eq {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) :
    (⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ : WkpU d 1 p U hU)
      - ⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ = u := by
  apply Subtype.ext
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_sub (posPartClass hU u.val).1 (negPartClass hU u.val).1,
    posPartClass_coe hU u.val, negPartClass_coe hU u.val] with x hsub h1 h2
  change ((posPartClass hU u.val).1 - (negPartClass hU u.val).1 : (Fin d → ℝ) →ₘ[μU d U] ℝ) x = _
  rw [hsub, Pi.sub_apply, h1, h2]
  exact max_zero_sub_max_neg_zero_eq_self _

/-- **`Du = 0` a.e. on `{u = 0}`.** -/
theorem weakDeriv_eq_zero_of_eq_zero_ae {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    ∀ᵐ x ∂(μU d U), (u : (Fin d → ℝ) → ℝ) x = 0 →
      (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x = 0 := by
  set P : WkpU d 1 p U hU := ⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ with hP
  set N : WkpU d 1 p U hU := ⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ with hN
  have hu : P - N = u := posPart_sub_negPart_eq u
  have hsub := WkpU.weakDeriv_sub P N 1 le_rfl (fun _ ↦ i)
  rw [hu] at hsub
  filter_upwards [hsub, weakDeriv_posPartClass_ae u i, weakDeriv_negPartClass_ae u i]
    with x h1 h2 h3 hx0
  have h2' : (WkpU.weakDeriv P 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x = _ := h2
  have h3' : (WkpU.weakDeriv N 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x = _ := h3
  rw [h1, h2', h3', hx0]
  simp

/-! ## Casewise formulas -/

/-- `Du⁺ = Du` a.e. on `{u > 0}` and `Du⁺ = 0` a.e. on `{u ≤ 0}`. -/
theorem weakDeriv_posPartClass_cases {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    ∀ᵐ x ∂(μU d U),
      (0 < (u : (Fin d → ℝ) → ℝ) x →
        (WkpU.weakDeriv (⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ :
          WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x
        = (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x) ∧
      ((u : (Fin d → ℝ) → ℝ) x ≤ 0 →
        (WkpU.weakDeriv (⟨posPartClass hU u.val, posPartClass_mem_WkpU u⟩ :
          WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x = 0) := by
  filter_upwards [weakDeriv_posPartClass_ae u i] with x hx
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hx, ite_eq_left h, one_mul]
  · rw [hx, ite_eq_right (not_lt.mpr h), zero_mul]

/-- `Du⁻ = −Du` a.e. on `{u < 0}` and `Du⁻ = 0` a.e. on `{u ≥ 0}`. -/
theorem weakDeriv_negPartClass_cases {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    ∀ᵐ x ∂(μU d U),
      ((u : (Fin d → ℝ) → ℝ) x < 0 →
        (WkpU.weakDeriv (⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ :
          WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x
        = -(WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x) ∧
      (0 ≤ (u : (Fin d → ℝ) → ℝ) x →
        (WkpU.weakDeriv (⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ :
          WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x = 0) := by
  filter_upwards [weakDeriv_negPartClass_ae u i] with x hx
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hx, ite_eq_left h, neg_one_mul]
  · rw [hx, ite_eq_right (not_lt.mpr h), zero_mul]

/-- `Du⁻ = 0` a.e. on `{u > 0}` and `Du⁻ = −Du` a.e. on `{u ≤ 0}` (using `Du = 0` a.e. on
`{u = 0}`). -/
theorem weakDeriv_negPartClass_cases' {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    ∀ᵐ x ∂(μU d U),
      (0 < (u : (Fin d → ℝ) → ℝ) x →
        (WkpU.weakDeriv (⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ :
          WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x = 0) ∧
      ((u : (Fin d → ℝ) → ℝ) x ≤ 0 →
        (WkpU.weakDeriv (⟨negPartClass hU u.val, negPartClass_mem_WkpU u⟩ :
          WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x
        = -(WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x) := by
  filter_upwards [weakDeriv_negPartClass_ae u i, weakDeriv_eq_zero_of_eq_zero_ae u i]
    with x hx hx0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hx, ite_eq_right (not_lt.mpr h.le), zero_mul]
  · rcases lt_or_eq_of_le h with hlt | heq
    · rw [hx, ite_eq_left hlt, neg_one_mul]
    · rw [hx, ite_eq_right (not_lt.mpr heq.ge), zero_mul, hx0 heq, neg_zero]

/-- `D|u| = Du` a.e. on `{u > 0}`, `D|u| = −Du` a.e. on `{u < 0}`, `D|u| = 0` a.e. on `{u = 0}`. -/
theorem weakDeriv_absClass_cases {hU : IsOpen U} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : WkpU d 1 p U hU) (i : Fin d) :
    ∀ᵐ x ∂(μU d U),
      (0 < (u : (Fin d → ℝ) → ℝ) x →
        (WkpU.weakDeriv (⟨absClass hU u.val, absClass_mem_WkpU u⟩ :
          WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x
        = (WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x) ∧
      ((u : (Fin d → ℝ) → ℝ) x < 0 →
        (WkpU.weakDeriv (⟨absClass hU u.val, absClass_mem_WkpU u⟩ :
          WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x
        = -(WkpU.weakDeriv u 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x) ∧
      ((u : (Fin d → ℝ) → ℝ) x = 0 →
        (WkpU.weakDeriv (⟨absClass hU u.val, absClass_mem_WkpU u⟩ :
          WkpU d 1 p U hU) 1 le_rfl (fun _ ↦ i) : (Fin d → ℝ) → ℝ) x = 0) := by
  filter_upwards [weakDeriv_absClass_ae u i] with x hx
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hx, Real.sign_of_pos h, one_mul]
  · rw [hx, Real.sign_of_neg h, neg_one_mul]
  · rw [hx, h, Real.sign_zero, zero_mul]

end Sobolev

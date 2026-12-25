import Mathlib.Algebra.Order.Chebyshev
import PDE.Inequalities.RellichKondrachovBall
import PDE.FunctionSpaces.SobolevSpace.PoincareClosedSubspace

/-!
# Poincaré inequality on the ball for functions vanishing on a set of positive measure

Throughout, `B = Metric.ball (0 : Fin d → ℝ) 1` is the sup-norm unit ball `(-1,1)ᵈ` of the
library's model `ℝᵀ = (Fin d → ℝ)` (the standing convention of `RellichKondrachovBall.lean` and
`SobolevExtensionBall.lean`), `μU d B = volume.restrict B`, and `H¹(B) = HkU d 1 B _` is the full
Sobolev space `W^{1,2}(B)` (no boundary condition).

**Main result** (`Sobolev.ZeroSet.poincare_zero_set_ball_sq`): for every `α > 0` there is a
constant `C = C(d, α)` such that

  `∫_B u² dx ≤ C ∫_B |Du|² dx`  whenever `u ∈ H¹(B)` and `|{x ∈ B : u(x) = 0}| ≥ α`.

The proof is the "orthogonal decomposition" argument: with `m = ⨍_B u` the average and
`E = {u = 0}`, one has `|u − m| = |m|` on `E`, so `|E| m² ≤ ‖u − m‖²_{L²(B)}`
(`measure_zeroSet_mul_sq_average_le`); the Poincaré–Wirtinger inequality on the ball
(`Sobolev.poincare_wirtinger_ball`, itself a consequence of Rellich–Kondrachov compactness)
bounds `‖u − m‖_{L²(B)}` by the gradient, and `∫_B u² = ∫_B (u − m)² + |B| m²`
(`integral_sq_eq_sq_sub_average_add`).

Variants: `poincare_zero_set_ball_sq` (`‖u‖²_{L²} ≤ C Σᵢ ‖∂ᵢu‖²_{L²}` in `Lp` norms),
`poincare_zero_set_ball_integral` (as real integrals `∫_B u² ≤ C Σᵢ ∫_B (∂ᵢu)²`),
`poincare_zero_set_ball_H1` (the full `H¹(B)` norm is controlled by the gradient:
`‖u‖²_{H¹(B)} ≤ C Σᵢ ‖∂ᵢu‖²_{L²}`).

The zero set is `{x ∈ B | u x = 0}` for the (strongly measurable) canonical representative
`⇑u`; its measure does not depend on the choice of representative.
-/

open MeasureTheory ENNReal Set Filter
open scoped InnerProductSpace

namespace Sobolev.ZeroSet

variable {d : ℕ+}

/-- The measurable representative of a Sobolev function. -/
theorem measurable_coe {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : WkpU d k p U hU) : Measurable (⇑u : (Fin d → ℝ) → ℝ) :=
  (AEEqFun.stronglyMeasurable _).measurable

/-- The zero set `{x ∈ U | u x = 0}` of a Sobolev function is measurable. -/
theorem measurableSet_zeroSet {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (u : WkpU d k p U hU) : MeasurableSet {x ∈ U | (u : (Fin d → ℝ) → ℝ) x = 0} :=
  hU.measurableSet.inter (measurable_coe u (measurableSet_singleton 0))

/-- `‖toLp u‖² = ∫_U u²`. -/
theorem norm_toLp_sq_eq_integral {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : WkpU d k 2 U hU) :
    ‖WkpU.toLp u‖ ^ 2 = ∫ x, (u : (Fin d → ℝ) → ℝ) x ^ 2 ∂(μU d U) := by
  rw [WkpU.norm_toLp_eq_toReal, ← Real.rpow_natCast, ENNReal.toReal_rpow, Nat.cast_ofNat,
    eLpNorm_sq_toReal_mul _ (WkpU.memLp u)]
  exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)

/-- `‖∂ᵢu‖² = ∫_U (∂ᵢu)²`. -/
theorem norm_derivtoLp_sq_eq_integral {k : ℕ} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
    (u : WkpU d k 2 U hU) (n : ℕ+) (hn : n ≤ k) (s : Fin n → Fin d) :
    ‖WkpU.derivtoLp u n hn s‖ ^ 2
      = ∫ x, (WkpU.weakDeriv u n hn s : (Fin d → ℝ) → ℝ) x ^ 2 ∂(μU d U) := by
  rw [WkpU.norm_derivtoLp_eq_toReal, ← Real.rpow_natCast, ENNReal.toReal_rpow, Nat.cast_ofNat,
    eLpNorm_sq_toReal_mul _ (WkpU.weakDeriv_memLp u n hn s)]
  exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)

section Ball

local notation "B" => Metric.ball (0 : Fin d → ℝ) 1

theorem isFiniteMeasure_ball : IsFiniteMeasure (μU d B) :=
  ⟨by rw [μU, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

theorem volume_ball_toReal_pos : 0 < (volume B).toReal := by
  rw [Real.volume_pi_ball _ one_pos, ENNReal.toReal_ofReal (by positivity)]
  positivity

theorem measureReal_univ_ball : (μU d B).real univ = (volume B).toReal := by
  rw [μU, measureReal_restrict_apply_univ, measureReal_def]

/-- **Orthogonal decomposition**: `∫_B u² = ∫_B (u − ⨍_B u)² + |B| (⨍_B u)²`. -/
theorem integral_sq_eq_sq_sub_average_add (u : HkU d 1 B Metric.isOpen_ball) :
    ∫ x, (u : (Fin d → ℝ) → ℝ) x ^ 2 ∂(μU d B)
      = (∫ x, ((u : (Fin d → ℝ) → ℝ) x - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d B)) ^ 2 ∂(μU d B))
        + (volume B).toReal * (⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d B)) ^ 2 := by
  haveI := isFiniteMeasure_ball (d := d)
  set μ := μU d B with hμ
  set c : ℝ := ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂μ with hc
  have hvol : 0 < (volume B).toReal := volume_ball_toReal_pos
  have hint : Integrable (⇑u : (Fin d → ℝ) → ℝ) μ := (WkpU.memLp u).integrable one_le_two
  have hmean : ∫ x, (u : (Fin d → ℝ) → ℝ) x ∂μ = (volume B).toReal * c := by
    rw [hc, average_eq, smul_eq_mul, measureReal_univ_ball, ← mul_assoc,
      mul_inv_cancel₀ hvol.ne', one_mul]
  have hsq : Integrable (fun x => (u : (Fin d → ℝ) → ℝ) x ^ 2) μ := (WkpU.memLp u).integrable_sq
  have hlin : Integrable (fun x => -(2 * c) * (u : (Fin d → ℝ) → ℝ) x) μ := hint.const_mul _
  have hcst : Integrable (fun _ : Fin d → ℝ => c ^ 2) μ := integrable_const _
  have hexp : (fun x => ((u : (Fin d → ℝ) → ℝ) x - c) ^ 2)
      = fun x => ((u : (Fin d → ℝ) → ℝ) x ^ 2 + -(2 * c) * (u : (Fin d → ℝ) → ℝ) x) + c ^ 2 := by
    funext x; ring
  have hsum : Integrable
      (fun x => (u : (Fin d → ℝ) → ℝ) x ^ 2 + -(2 * c) * (u : (Fin d → ℝ) → ℝ) x) μ :=
    hsq.add hlin
  have hI1 : ∫ x, ((u : (Fin d → ℝ) → ℝ) x ^ 2 + -(2 * c) * (u : (Fin d → ℝ) → ℝ) x) + c ^ 2 ∂μ
      = (∫ x, (u : (Fin d → ℝ) → ℝ) x ^ 2 + -(2 * c) * (u : (Fin d → ℝ) → ℝ) x ∂μ)
        + ∫ _x, c ^ 2 ∂μ := integral_add hsum hcst
  have hI2 : ∫ x, (u : (Fin d → ℝ) → ℝ) x ^ 2 + -(2 * c) * (u : (Fin d → ℝ) → ℝ) x ∂μ
      = (∫ x, (u : (Fin d → ℝ) → ℝ) x ^ 2 ∂μ)
        + ∫ x, -(2 * c) * (u : (Fin d → ℝ) → ℝ) x ∂μ := integral_add hsq hlin
  rw [hexp, hI1, hI2, integral_const_mul, hmean, integral_const, smul_eq_mul,
    measureReal_univ_ball]
  ring

/-- **The zero set controls the average**: `|{u = 0}| (⨍_B u)² ≤ ∫_B (u − ⨍_B u)²`. -/
theorem measure_zeroSet_mul_sq_average_le (u : HkU d 1 B Metric.isOpen_ball) :
    (volume {x ∈ B | (u : (Fin d → ℝ) → ℝ) x = 0}).toReal
        * (⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d B)) ^ 2
      ≤ ∫ x, ((u : (Fin d → ℝ) → ℝ) x - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d B)) ^ 2
          ∂(μU d B) := by
  haveI := isFiniteMeasure_ball (d := d)
  set μ := μU d B with hμ
  set c : ℝ := ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂μ with hc
  set E : Set (Fin d → ℝ) := {x ∈ B | (u : (Fin d → ℝ) → ℝ) x = 0} with hE
  have hEm : MeasurableSet E := measurableSet_zeroSet Metric.isOpen_ball u
  have hEB : E ⊆ B := fun x hx => hx.1
  have hmem : MemLp (fun x => (u : (Fin d → ℝ) → ℝ) x - c) 2 μ :=
    (WkpU.memLp u).sub (memLp_const c)
  have hsq : Integrable (fun x => ((u : (Fin d → ℝ) → ℝ) x - c) ^ 2) μ := hmem.integrable_sq
  calc (volume E).toReal * c ^ 2
      = ∫ x in E, c ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hμ, μU, Measure.restrict_eq_self _ hEB]
    _ = ∫ x in E, ((u : (Fin d → ℝ) → ℝ) x - c) ^ 2 ∂μ := by
        refine setIntegral_congr_fun hEm fun x hx => ?_
        simp only [hE, mem_setOf_eq] at hx
        rw [hx.2, zero_sub, neg_sq]
    _ ≤ ∫ x, ((u : (Fin d → ℝ) → ℝ) x - c) ^ 2 ∂μ :=
        setIntegral_le_integral hsq (Eventually.of_forall fun x => sq_nonneg _)

/-- **Poincaré inequality with a zero set of measure `≥ α`** (`Lp`-norm form): for every `α > 0`
there is `C ≥ 0` with `‖u‖²_{L²(B)} ≤ C Σᵢ ‖∂ᵢu‖²_{L²(B)}` for all `u ∈ H¹(B)` with
`|{x ∈ B : u x = 0}| ≥ α`. -/
theorem poincare_zero_set_ball_sq {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HkU d 1 B Metric.isOpen_ball,
      ENNReal.ofReal α ≤ volume {x ∈ B | (u : (Fin d → ℝ) → ℝ) x = 0} →
      ‖WkpU.toLp u‖ ^ 2 ≤ C * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hPW⟩ := poincare_wirtinger_ball (d := d)
  have hvol : 0 < (volume B).toReal := volume_ball_toReal_pos
  refine ⟨(1 + (volume B).toReal / α) * C₀ ^ 2 * d, by positivity, fun u hu => ?_⟩
  haveI := isFiniteMeasure_ball (d := d)
  set μ := μU d B with hμ
  set c : ℝ := ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂μ with hc
  set E : Set (Fin d → ℝ) := {x ∈ B | (u : (Fin d → ℝ) → ℝ) x = 0} with hE
  set S : ℝ := ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ with hS
  set g : (Fin d → ℝ) → ℝ := fun x => (u : (Fin d → ℝ) → ℝ) x - c with hg
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hmem : MemLp g 2 μ := (WkpU.memLp u).sub (memLp_const c)
  -- the Poincaré–Wirtinger bound, squared, as a real integral
  have hN : ∫ x, g x ^ 2 ∂μ ≤ C₀ ^ 2 * S ^ 2 := by
    have h1 := hPW u
    have h2 : (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
      rw [← Real.rpow_natCast, ENNReal.toReal_rpow, Nat.cast_ofNat, eLpNorm_sq_toReal_mul g hmem]
      exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
    rw [← h2, ← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  -- the zero set has measure `≥ α`
  have hEα : α ≤ (volume E).toReal := by
    have hfin : volume E ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono fun x hx => hx.1) measure_ball_lt_top).ne
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hu
  have hEc : (volume E).toReal * c ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := measure_zeroSet_mul_sq_average_le u
  have hc2 : α * c ^ 2 ≤ ∫ x, g x ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_right hEα (sq_nonneg c)).trans hEc
  -- Cauchy–Schwarz for the sum
  have hCS : S ^ 2 ≤ d * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin d => ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hdec := integral_sq_eq_sq_sub_average_add u
  rw [norm_toLp_sq_eq_integral, hdec]
  have hG0 : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hkey : (volume B).toReal * c ^ 2 ≤ (volume B).toReal / α * ∫ x, g x ^ 2 ∂μ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    calc (volume B).toReal * c ^ 2 * α = (volume B).toReal * (α * c ^ 2) := by ring
      _ ≤ (volume B).toReal * ∫ x, g x ^ 2 ∂μ := mul_le_mul_of_nonneg_left hc2 hvol.le
  calc (∫ x, g x ^ 2 ∂μ) + (volume B).toReal * c ^ 2
      ≤ (1 + (volume B).toReal / α) * ∫ x, g x ^ 2 ∂μ := by linarith
    _ ≤ (1 + (volume B).toReal / α) * (C₀ ^ 2 * S ^ 2) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
    _ ≤ (1 + (volume B).toReal / α)
          * (C₀ ^ 2 * (d * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2)) := by
        gcongr
    _ = (1 + (volume B).toReal / α) * C₀ ^ 2 * d
          * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 := by ring

/-- **Poincaré inequality with a zero set of measure `≥ α`** (integral form): for every `α > 0`
there is `C = C(d, α) ≥ 0` with `∫_B u² dx ≤ C ∫_B |Du|² dx = C Σᵢ ∫_B (∂ᵢu)² dx` for all
`u ∈ H¹(B)` with `|{x ∈ B : u x = 0}| ≥ α`. -/
theorem poincare_zero_set_ball_integral {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HkU d 1 B Metric.isOpen_ball,
      ENNReal.ofReal α ≤ volume {x ∈ B | (u : (Fin d → ℝ) → ℝ) x = 0} →
      ∫ x, (u : (Fin d → ℝ) → ℝ) x ^ 2 ∂(μU d B)
        ≤ C * ∑ i : Fin d,
            ∫ x, (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) x ^ 2 ∂(μU d B) := by
  obtain ⟨C, hC0, hC⟩ := poincare_zero_set_ball_sq (d := d) hα
  refine ⟨C, hC0, fun u hu => ?_⟩
  have h := hC u hu
  rw [norm_toLp_sq_eq_integral] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun i _ => norm_derivtoLp_sq_eq_integral u 1 le_rfl (fun _ => i)

/-- **The gradient controls the full `H¹(B)` norm on the zero-set class**: for every `α > 0`
there is `C ≥ 0` with `‖u‖²_{H¹(B)} ≤ C Σᵢ ‖∂ᵢu‖²_{L²(B)}` whenever `|{x ∈ B : u x = 0}| ≥ α`. -/
theorem poincare_zero_set_ball_H1 {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HkU d 1 B Metric.isOpen_ball,
      ENNReal.ofReal α ≤ volume {x ∈ B | (u : (Fin d → ℝ) → ℝ) x = 0} →
      ‖u‖ ^ 2 ≤ C * ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := poincare_zero_set_ball_sq (d := d) hα
  refine ⟨2 * C + 2 * d, by positivity, fun u hu => ?_⟩
  set S : ℝ := ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ with hS
  set Q : ℝ := ∑ i : Fin d, ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖ ^ 2 with hQ
  have h1 : ‖u‖ ≤ ‖WkpU.toLp u‖ + S := WkpU.norm_le_norm_toLp_add_sum u
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hCS : S ^ 2 ≤ d * Q := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin d => ‖WkpU.derivtoLp u 1 le_rfl (fun _ => i)‖)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have h2 : ‖WkpU.toLp u‖ ^ 2 ≤ C * Q := hC u hu
  have h3 : ‖u‖ ^ 2 ≤ (‖WkpU.toLp u‖ + S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 : (‖WkpU.toLp u‖ + S) ^ 2 ≤ 2 * ‖WkpU.toLp u‖ ^ 2 + 2 * S ^ 2 := by
    nlinarith [sq_nonneg (‖WkpU.toLp u‖ - S)]
  calc ‖u‖ ^ 2 ≤ 2 * ‖WkpU.toLp u‖ ^ 2 + 2 * S ^ 2 := h3.trans h4
    _ ≤ 2 * (C * Q) + 2 * (d * Q) := by gcongr
    _ = (2 * C + 2 * d) * Q := by ring

end Ball

end Sobolev.ZeroSet

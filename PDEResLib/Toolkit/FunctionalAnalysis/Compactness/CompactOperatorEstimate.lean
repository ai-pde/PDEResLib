import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Removing a compact term from an estimate

Let `J : X → Y` be a compact and `D : X → Z` a continuous linear map on a Banach space `X`, with
`‖x‖ ≤ K (‖J x‖ + ‖D x‖)`. If `D x = 0` forces `J x = 0`, then `‖J x‖ ≤ C ‖D x‖`, and so
`‖x‖ ≤ C' ‖D x‖`: the compact term can be dropped from the right-hand side.

## Main results

* `PDEResLib.exists_norm_apply_le_of_isCompactOperator`: the estimate `‖J x‖ ≤ C ‖D x‖`.

## Implementation notes

* The proof is by contradiction and gives no value for `C`.
* Poincaré inequalities are the case where `X` is a Sobolev space, `J` its inclusion into `Lᵖ` and
  `D` the differential, together with a further continuous map such as the trace.

## References

* J. Peetre, *Another approach to elliptic boundary problems*, Communications on Pure and Applied
  Mathematics 14, 1961.
-/

open Filter Topology

namespace PDEResLib

/-- **A compact term can be removed from an estimate**: for `J : X → Y` compact and `D : X → Z`
continuous, linear on a Banach space `X`, with `‖x‖ ≤ K (‖J x‖ + ‖D x‖)` for all `x`, if `D x = 0`
implies `J x = 0`, then there is `C > 0` with `‖J x‖ ≤ C ‖D x‖` for all `x`. -/
theorem exists_norm_apply_le_of_isCompactOperator {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {J : X →L[ℝ] Y} (hJ : IsCompactOperator J)
    (D : X →L[ℝ] Z) {K : ℝ} (hK : ∀ x, ‖x‖ ≤ K * (‖J x‖ + ‖D x‖))
    (h0 : ∀ x, D x = 0 → J x = 0) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖J x‖ ≤ C * ‖D x‖ := by
  by_contra hcon
  push Not at hcon
  choose u hu using fun n : ℕ ↦ hcon ((n : ℝ) + 1) (by positivity)
  have hpos (n) : 0 < ‖J (u n)‖ := (by positivity : (0 : ℝ) ≤ _).trans_lt (hu n)
  set v : ℕ → X := fun n ↦ ‖J (u n)‖⁻¹ • u n
  have hJv (n) : ‖J (v n)‖ = 1 := by
    simp only [v, map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
  have hDv (n : ℕ) : ‖D (v n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    simp only [v, map_smul, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_le_iff₀ (hpos n), mul_one_div, le_div_iff₀ (by positivity), mul_comm]
    exact (hu n).le
  have hD0 : Tendsto (fun n ↦ D (v n)) atTop (𝓝 0) :=
    squeeze_zero_norm hDv tendsto_one_div_add_atTop_nhds_zero_nat
  have hK0 : 0 ≤ K := by
    by_contra! h
    nlinarith [hK (v 0), norm_nonneg (v 0), hJv 0, norm_nonneg (D (v 0))]
  have hvb (n : ℕ) : ‖v n‖ ≤ K * 2 := (hK _).trans <| by
    gcongr
    rw [hJv]
    linarith [hDv n, (div_le_one (by positivity)).2 (by simp : (1 : ℝ) ≤ (n : ℝ) + 1)]
  obtain ⟨a, -, φ, hφ, ha⟩ := (hJ.isCompact_closure_image_closedBall (K * 2)).tendsto_subseq
    fun n ↦ subset_closure ⟨v n, mem_closedBall_zero_iff.2 (hvb n), rfl⟩
  have hcau : CauchySeq (v ∘ φ) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h1 := cauchySeq_iff_tendsto_dist_atTop_0.1 ha.cauchySeq
    have h2 := cauchySeq_iff_tendsto_dist_atTop_0.1 (hD0.comp hφ.tendsto_atTop).cauchySeq
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using (h1.add h2).const_mul K)
    simpa only [dist_eq_norm, Function.comp_apply, map_sub] using hK (v (φ n.1) - v (φ n.2))
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  have hDw : D w = 0 :=
    tendsto_nhds_unique ((D.continuous.tendsto w).comp hw) (hD0.comp hφ.tendsto_atTop)
  have hJw : ‖J w‖ = 1 := tendsto_nhds_unique ((J.continuous.tendsto w).comp hw).norm
    (by simp [Function.comp_def, hJv])
  simp [h0 w hDw] at hJw

end PDEResLib

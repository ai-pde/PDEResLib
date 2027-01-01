import PDEResLib.Toolkit.FunctionSpaces.BMO.VMO.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Basic

/-!
# The critical Sobolev space is contained in `VMO`

For `u ∈ W^{1,n}(ℝⁿ; F)`, `n ≥ 1`, Poincaré's inequality on a cube `Q` gives
`⨍_Q |u - u_Q| ≤ C (∫_Q |Du|ⁿ)^{1/n}`, with `C` independent of `Q`. Hence `u ∈ BMO`, with
`‖u‖_BMO ≤ C ‖Du‖_{Lⁿ}`. Test functions are dense in `W^{1,n}(ℝⁿ; F)` and
uniformly continuous, hence in `VMO`, which is closed in `BMO`; so `u ∈ VMO`.

## Main results

* `BMO.exists_meanOsc_le_eLpNorm_weakFDeriv`: the estimate on cubes;
* `BMO.exists_seminorm_le_eLpNorm_weakFDeriv`: `‖u‖_BMO ≤ C ‖Du‖_{Lⁿ}`;
* `BMO.memVMO_of_memWkp`: `W^{1,n}(ℝⁿ) ⊂ VMO`.
-/

open MeasureTheory Filter Topology Set TopologicalSpace PDEResLib
open scoped ENNReal

noncomputable section

namespace BMO

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The open cube as an element of `Opens`. -/
def cubeOpens (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨cube c r, isOpen_cube c r⟩

/-- Cubes are convex. -/
theorem convex_cube (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Convex ℝ (cube c r) := by
  intro x hx y hy a b ha hb hab i
  have h1 := abs_lt.1 (hx i)
  have h2 := abs_lt.1 (hy i)
  have e : (a • x + b • y) i - c i = a * (x i - c i) + b * (y i - c i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (c i) * hab
  rw [e, abs_lt]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    constructor <;> linarith
  · constructor <;> nlinarith

variable (n F) in
/-- On cubes, the mean oscillation is bounded by the `Lⁿ` norm of the gradient. -/
theorem exists_meanOsc_le_eLpNorm_weakFDeriv (hn : 0 < n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → F) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r → MemWkp volume (cubeOpens c r) n 1 u → meanOsc u (cube c r) ≤
        C * eLpNorm (weakFDeriv volume (cubeOpens c r) u) n (volume.restrict (cube c r)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_sub_setAverage_le
    (volume : Measure (EuclideanSpace ℝ (Fin n))) F (by rwa [hfin])
  rw [hfin] at h
  refine ⟨ENNReal.ofReal (C * √n ^ n), ENNReal.ofReal_ne_top, fun u c r hr hu ↦ ?_⟩
  have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiam : ∀ x ∈ cube c r, ∀ y ∈ cube c r, ‖x - y‖ ≤ √n * (2 * r) := fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    have h1 := dist_le_of_mem_cube hr.le hx
    have h2 := dist_le_of_mem_cube hr.le hy
    have h3 := dist_triangle_right x y c
    linarith
  set V := volume (cube c r) with hV
  have hV0 : V ≠ 0 := (volume_cube_pos c hr).ne'
  have hVt : V ≠ ⊤ := volume_cube_ne_top c r
  have h1 := h (cubeOpens c r) (convex_cube c r) _ hdiam (cube c r) subset_rfl hV0 n hn1 u hu
  set G := eLpNorm (weakFDeriv volume (cubeOpens c r) u) n (volume.restrict (cube c r))
  have hm : AEStronglyMeasurable (fun x ↦ u x - ⨍ y in cube c r, u y)
      (volume.restrict (cube c r)) := hu.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const
  have h2 : ∫⁻ x in cube c r, ‖u x - ⨍ y in cube c r, u y‖ₑ ≤
      eLpNorm (fun x ↦ u x - ⨍ y in cube c r, u y) n (volume.restrict (cube c r)) *
        V ^ (1 - 1 / (n : ℝ)) := by
    have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hn1 hm
    rw [eLpNorm_one_eq_lintegral_eNorm hm, Measure.restrict_apply_univ] at h3
    simpa using h3
  have hD : ENNReal.ofReal (C * (√n * (2 * r)) ^ n) = ENNReal.ofReal (C * √n ^ n) * V := by
    rw [hV, volume_cube c hr.le, ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]
  rw [meanOsc, setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ x in cube c r, ‖u x - ⨍ y in cube c r, u y‖ₑ
      ≤ ENNReal.ofReal (C * (√n * (2 * r)) ^ n) * V ^ (-(1 - 1 / (n : ℝ))) * G *
          V ^ (1 - 1 / (n : ℝ)) := h2.trans (by gcongr; exact h1)
    _ = ENNReal.ofReal (C * √n ^ n) * G * V *
          (V ^ (-(1 - 1 / (n : ℝ))) * V ^ (1 - 1 / (n : ℝ))) := by rw [hD]; ring
    _ = ENNReal.ofReal (C * √n ^ n) * G * V := by
        rw [← ENNReal.rpow_add _ _ hV0 hVt, neg_add_cancel, ENNReal.rpow_zero, mul_one]

variable (n F) in
/-- For `u ∈ W^{1,n}(ℝⁿ)`, the mean oscillation over a cube is bounded by the `Lⁿ` norm of the
gradient on the cube. -/
theorem exists_meanOsc_le_of_memWkp (hn : 0 < n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : EuclideanSpace ℝ (Fin n) → F, MemWkp volume ⊤ n 1 u →
      ∀ c r, 0 < r → meanOsc u (cube c r) ≤
        C * eLpNorm (weakFDeriv volume ⊤ u) n (volume.restrict (cube c r)) := by
  obtain ⟨C, hC, h⟩ := exists_meanOsc_le_eLpNorm_weakFDeriv n F hn
  refine ⟨C, hC, fun u hu c r hr ↦ ?_⟩
  have hu' : MemWkp volume (cubeOpens c r) n 1 u := hu.mono_set le_top
  refine (h u c r hr hu').trans_eq ?_
  congr 1
  exact eLpNorm_congr_ae ((hu'.hasWeakFDeriv_weakFDeriv le_rfl).ae_eq
    ((hu.hasWeakFDeriv_weakFDeriv le_rfl).mono le_top))

variable (n F) in
/-- `‖u‖_BMO ≤ C ‖Du‖_{Lⁿ}` for `u ∈ W^{1,n}(ℝⁿ)`. -/
theorem exists_seminorm_le_eLpNorm_weakFDeriv (hn : 0 < n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : EuclideanSpace ℝ (Fin n) → F, MemWkp volume ⊤ n 1 u →
      seminorm u ≤ C * eLpNorm (weakFDeriv volume ⊤ u) n volume := by
  obtain ⟨C, hC, h⟩ := exists_meanOsc_le_of_memWkp n F hn
  refine ⟨C, hC, fun u hu ↦ seminormOn_le_of_forall fun c r hr _ ↦ (h u hu c r hr).trans ?_⟩
  gcongr
  exact Measure.restrict_le_self

/-- **`W^{1,n}(ℝⁿ) ⊂ VMO`.** -/
theorem memVMO_of_memWkp (hn : 0 < n) {u : EuclideanSpace ℝ (Fin n) → F}
    (hu : MemWkp volume ⊤ n 1 u) : MemVMO u := by
  have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  obtain ⟨C, hC, h⟩ := exists_seminorm_le_eLpNorm_weakFDeriv n F hn
  have hBMO {w : EuclideanSpace ℝ (Fin n) → F} (hw : MemWkp volume ⊤ n 1 w) : MemBMO w := by
    refine ⟨fun c r _ _ ↦ ?_, (h w hw).trans_lt (ENNReal.mul_lt_top hC.lt_top ?_)⟩
    · have : IsFiniteMeasure (volume.restrict (cube c r)) :=
        isFiniteMeasure_restrict.2 (volume_cube_ne_top c r)
      exact (hw.memLp.mono_measure (by simpa using Measure.restrict_le_self)).integrable hn1
    · simpa using (hw.memLp_weakFDeriv le_rfl).eLpNorm_lt_top
  -- approximation by test functions
  refine .of_forall_exists (hBMO hu) fun ε hε ↦ ?_
  obtain ⟨φ, hφ⟩ := hu.exists_testFunction_eLpNorm_sub_le hn1 (ENNReal.natCast_ne_top n)
    (ENNReal.div_pos hε.ne' hC).ne'
  have hφW : MemWkp volume ⊤ n 1 φ := memWkp_testFunction φ
  refine ⟨φ, memVMO_of_uniformContinuous (hBMO hφW)
    (φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous),
    (h _ (hu.sub hφW)).trans ?_⟩
  have hD := ((hu.sub hφW).hasWeakFDeriv_weakFDeriv le_rfl).ae_eq
    ((hu.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (hasWeakFDeriv_of_contDiff (φ.contDiff.of_le (by simp))))
  rw [Opens.coe_top, Measure.restrict_univ] at hD
  have h1 := hφ 1 le_rfl
  rw [eLpNorm_iteratedFDeriv_one_sub, eLpNorm_sub_comm, ← eLpNorm_congr_ae hD] at h1
  exact (mul_le_mul_right h1 C).trans ENNReal.mul_div_le

end BMO

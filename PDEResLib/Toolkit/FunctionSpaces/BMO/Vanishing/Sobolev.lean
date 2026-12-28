import Mathlib.MeasureTheory.Function.UniformIntegrable
import PDEResLib.Toolkit.FunctionSpaces.BMO.Vanishing.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Basic

/-!
# The critical Sobolev space is contained in `VMO`

For `u ∈ W^{1,n}(ℝⁿ; F)`, `n ≥ 1`, Poincaré's inequality on a cube `Q` gives
`⨍_Q |u - u_Q| ≤ C (∫_Q |Du|ⁿ)^{1/n}`, with `C` independent of `Q`. Hence `u ∈ BMO`, with
`‖u‖_BMO ≤ C ‖Du‖_{Lⁿ}`, and by absolute continuity of the integral `u ∈ VMO`.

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
  have huL : MemLp u n volume := by
    have := hu.memLp
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  have hDL : MemLp (weakFDeriv volume ⊤ u) n volume := by
    have := hu.memLp_weakFDeriv le_rfl
    rwa [Opens.coe_top, Measure.restrict_univ] at this
  have hb : MemBMO u := by
    refine ⟨fun c r _ _ ↦ ?_, ?_⟩
    · have : IsFiniteMeasure (volume.restrict (cube c r)) :=
        isFiniteMeasure_restrict.2 (volume_cube_ne_top c r)
      exact (huL.restrict _).integrable hn1
    · obtain ⟨C, hC, h⟩ := exists_seminorm_le_eLpNorm_weakFDeriv n F hn
      exact (h u hu).trans_lt (ENNReal.mul_lt_top hC.lt_top hDL.eLpNorm_lt_top)
  obtain ⟨C, hC, h⟩ := exists_meanOsc_le_of_memWkp n F hn
  refine (memVMO_iff hb).2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ C * ENNReal.ofReal η ≤ ε := by
    have h1 : Tendsto (fun η : ℝ ↦ C * ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := C)
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        (.inr hC)
      simpa using h2
    obtain ⟨η, h2, h3⟩ := (((ENNReal.tendsto_nhds_zero.1 h1) ε hε).and self_mem_nhdsWithin).exists
    exact ⟨η, h3, h2⟩
  obtain ⟨d', hd', hdD⟩ := MemLp.eLpNorm_indicator_le hn1 (ENNReal.natCast_ne_top n) hDL
    (ENNReal.ofReal_pos.2 hη)
  obtain ⟨d, hd, hdd'⟩ : ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d ≤ d' := by
    rcases eq_or_ne d' ⊤ with rfl | hdt
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨d'.toReal, ENNReal.toReal_pos hd'.ne' hdt, ENNReal.ofReal_toReal_le⟩
  -- cubes of small half-side have small volume
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ (2 * δ) ^ n ≤ d := by
    have h1 : Tendsto (fun δ : ℝ ↦ (2 * δ) ^ n) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun δ : ℝ ↦ (2 * δ) ^ n := by fun_prop
      have h3 := h2.tendsto 0
      simp only [mul_zero, zero_pow hn.ne'] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h2, h3⟩ := ((h1.eventually_le_const hd).and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  refine ⟨δ, hδ, oscModulus_le_of_forall fun c r hr hrδ ↦ (h u hu c r hr).trans (le_trans ?_ hηε)⟩
  gcongr
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_cube c r).nullMeasurableSet]
  refine hdD _ (measurableSet_cube c r).nullMeasurableSet (le_trans ?_ hdd')
  rw [volume_cube c hr.le]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hδd)
  gcongr

end BMO

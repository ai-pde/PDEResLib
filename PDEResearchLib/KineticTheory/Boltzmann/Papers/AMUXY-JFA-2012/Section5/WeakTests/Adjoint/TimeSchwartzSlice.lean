import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.PhysicalEquation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Time derivatives of Schwartz phase slices

The paper's weak formulation uses spacetime tests `φ(t, x, v)`, while the framework's weak equation
uses time-dependent tests valued in the energy space. This file shows that the time slices
`t ↦ φ(t, ·)` of a Schwartz spacetime test form a `C¹` curve in the Schwartz space of the phase
variables, whose derivative is the slice of `∂_t φ`. Composing with the continuous lift of
`SchwartzPhaseLift` gives admissible framework tests.

## Main results

* `schwartzTimeSlice`: the slice at time `t`.
* `continuous_schwartzTimeSlice`: continuity in the Schwartz topology.
* `tendsto_slope_schwartzTimeSlice`: convergence of the time difference quotients.
* `hasDerivAt_schwartzTimeSlice_comp`, `contDiff_schwartzTimeSlice_comp`: differentiability after
  any continuous linear map.
-/

open Filter LineDeriv PDEResLib Set
open scoped ContDiff LineDeriv SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "S" => 𝓢(E, ℝ)
local notation "Q" => 𝓢(ℝ × E, ℝ)
local notation "τ" => ((1, 0) : ℝ × E)

/-- The embedding `z ↦ (t, z)` of the phase space into spacetime at time `t`. -/
private def phaseAtTime (t : ℝ) (z : E) : ℝ × E := (t, z)

/-- The time embedding has temperate growth. -/
private theorem phaseAtTime_temperate (t : ℝ) : (phaseAtTime (E := E) t).HasTemperateGrowth := by
  have he : phaseAtTime (E := E) t = fun z =>
      (t, 0) + (ContinuousLinearMap.inr ℝ ℝ E) z := by funext z; simp [phaseAtTime]
  rw [he]
  have h : (fun _ : E => (t, (0 : E))).HasTemperateGrowth :=
    Function.HasTemperateGrowth.const _
  exact h.add (ContinuousLinearMap.inr ℝ ℝ E).hasTemperateGrowth

/-- The time embedding is antilipschitz, so composition with it preserves Schwartz functions. -/
private theorem phaseAtTime_antilipschitz (t : ℝ) : AntilipschitzWith 1 (phaseAtTime (E := E) t) := by
  intro x y
  simp [phaseAtTime, Prod.edist_eq]

/-- A time slice of a Schwartz spacetime test is a Schwartz phase field. -/
def schwartzTimeSlice (f : Q) (t : ℝ) : S :=
  SchwartzMap.compCLMOfAntilipschitz ℝ (phaseAtTime_temperate (E := E) t) (phaseAtTime_antilipschitz (E := E) t) f

@[simp] theorem schwartzTimeSlice_apply (f : Q) (t : ℝ) (z : E) :
    schwartzTimeSlice f t z = f (t, z) :=
  rfl

/-- Phase line derivatives commute with time slicing. -/
theorem lineDeriv_schwartzTimeSlice (f : Q) (t : ℝ) (m : E) :
    ∂_{m} (schwartzTimeSlice f t) = schwartzTimeSlice (∂_{((0, m) : ℝ × E)} f) t := by
  ext z
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, schwartzTimeSlice_apply]
  have hi : HasFDerivAt (phaseAtTime (E := E) t) (ContinuousLinearMap.inr ℝ ℝ E) z := by
    change HasFDerivAt (fun y : E => (t, y)) _ z
    simpa only [Prod.mk_add_mk, add_zero, zero_add, ContinuousLinearMap.inr_apply] using
      ((ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
      (x := z)).const_add (t, 0)
  exact congrArg (fun L : E →L[ℝ] ℝ => L m)
    ((f.differentiable (t, z)).hasFDerivAt.comp z hi).fderiv

/-- Iterated phase line derivatives commute with time slicing. -/
private theorem iteratedLineDeriv_schwartzTimeSlice (f : Q) (t : ℝ) {n : ℕ} (m : Fin n → E) :
    ∂^{m} (schwartzTimeSlice f t) = schwartzTimeSlice (∂^{fun j => ((0, m j) : ℝ × E)} f) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ih,
      lineDeriv_schwartzTimeSlice]
    rfl

/-- Line derivatives of a Schwartz function commute (symmetry of second derivatives). -/
private theorem schwartzLineDeriv_comm (f : Q) (a b : ℝ × E) :
    ∂_{a} (∂_{b} f) = ∂_{b} (∂_{a} f) := by
  ext z
  have h := ((f.smooth ⊤).fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have he (c : ℝ × E) : ((∂_{c} f : Q) : ℝ × E → ℝ) = fun y => fderiv ℝ f y c :=
    funext fun y => SchwartzMap.lineDerivOp_apply_eq_fderiv c f y
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [he, he, fderiv_clm_apply (h z) (differentiableAt_const _),
    fderiv_clm_apply (h z) (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact ((f.smooth ⊤).contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)).eq a b

/-- A line derivative commutes with an iterated line derivative. -/
private theorem schwartzLineDeriv_iterated_comm (f : Q) (a : ℝ × E)
    {n : ℕ} (m : Fin n → ℝ × E) : ∂_{a} (∂^{m} f) = ∂^{m} (∂_{a} f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, schwartzLineDeriv_comm, ih]

/-- The iterated phase derivative of the slice, evaluated at a point, is differentiable in time with
derivative given by the slice of `∂_t φ`. -/
private theorem hasDerivAt_iteratedTimeSlice (f : Q) (t : ℝ) (z : E)
    {n : ℕ} (m : Fin n → E) :
    HasDerivAt (fun s => iteratedFDeriv ℝ n (schwartzTimeSlice f s) z m)
      (iteratedFDeriv ℝ n (schwartzTimeSlice (∂_{τ} f) t) z m) t := by
  simp_rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, iteratedLineDeriv_schwartzTimeSlice,
    schwartzTimeSlice_apply, ← schwartzLineDeriv_iterated_comm f τ,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let j : ℝ →L[ℝ] (ℝ × E) := ContinuousLinearMap.inl ℝ ℝ E
  have hJ : HasFDerivAt (fun s : ℝ => (s, z)) j t := by
    simpa [j] using (j.hasFDerivAt (x := t)).add_const (0, z)
  exact ((SchwartzMap.differentiable _ _).hasFDerivAt.comp t hJ).hasDerivAt

/-- The weighted iterated derivatives of a slice are bounded by the corresponding spacetime Schwartz
seminorm. -/
private theorem weighted_iteratedTimeSlice_le (f : Q) (k n : ℕ) (t : ℝ) (z : E)
    (m : Fin n → E) :
    ‖‖z‖ ^ k * iteratedFDeriv ℝ n (schwartzTimeSlice f t) z m‖ ≤
      SchwartzMap.seminorm ℝ k n f * ∏ j, ‖m j‖ := by
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _),
    ← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, iteratedLineDeriv_schwartzTimeSlice,
    schwartzTimeSlice_apply, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  let m' (j : Fin n) : ℝ × E := (0, m j)
  have hm (j : Fin n) : ‖m' j‖ = ‖m j‖ := by simp [m', Prod.norm_def]
  have h := (iteratedFDeriv ℝ n f (t, z)).le_opNorm m'
  simp_rw [hm] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [← mul_assoc]
  have hz : ‖z‖ ≤ ‖(t, z)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz k)
      (norm_nonneg _)).trans (SchwartzMap.le_seminorm ℝ k n f (t, z))) (by positivity)

/-- A pointwise bound on the weighted iterated derivatives bounds the Schwartz seminorm. -/
private theorem seminorm_le_of_weightedIterated_le (u : S) (k n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (z : E) (m : Fin n → E),
      ‖‖z‖ ^ k * iteratedFDeriv ℝ n u z m‖ ≤ C * ∏ j, ‖m j‖) :
    SchwartzMap.seminorm ℝ k n u ≤ C := by
  apply SchwartzMap.seminorm_le_bound ℝ k n u hC
  intro z
  rw [← Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) k), ← norm_smul]
  exact (ContinuousMultilinearMap.opNorm_le_iff hC).mpr fun m => h z m

/-- A real function with derivative bounded by `C` is `C`-Lipschitz. -/
private theorem norm_sub_le_of_hasDerivAt {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    {C : ℝ} (hC : ∀ t, ‖g t‖ ≤ C) (s t : ℝ) : ‖f s - f t‖ ≤ C * |s - t| := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
    (fun t _ => (hf t).differentiableAt) (fun t _ => by simpa only [(hf t).deriv] using hC t)
    convex_univ (mem_univ t) (mem_univ s)

/-- A real function with second derivative bounded by `C` has difference quotients within
`C |s − t|` of the derivative. -/
private theorem slope_sub_le_of_secondDeriv {f g h : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    {C : ℝ} (hC : ∀ t, ‖h t‖ ≤ C) {s t : ℝ} (hst : s ≠ t) :
    ‖(s - t)⁻¹ * (f s - f t) - g t‖ ≤ C * |s - t| := by
  let d := s - t
  let φ (r : ℝ) := f (t + r * d) - r * (d * g t)
  have hn : d ≠ 0 := sub_ne_zero.mpr hst
  have hD (r : ℝ) : HasDerivAt φ (d * (g (t + r * d) - g t)) r := by
    have hi : HasDerivAt (fun r => t + r * d) d r :=
      ((hasDerivAt_id r).mul_const d).const_add t |>.congr_deriv (by rw [one_mul])
    have h := ((hf (t + r * d)).comp r hi).sub ((hasDerivAt_id r).mul_const (d * g t))
    simp only [id_eq, one_mul] at h
    change HasDerivAt φ (g (t + r * d) * d - d * g t) r at h
    exact h.congr_deriv (by ring)
  have hB (r : ℝ) (hr : r ∈ Ico 0 1) :
      ‖d * (g (t + r * d) - g t)‖ ≤ C * |d| ^ 2 := by
    have h := norm_sub_le_of_hasDerivAt hg hC (t + r * d) t
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr.1] at h
    rw [norm_mul, Real.norm_eq_abs d, pow_two]
    have hC₀ := (norm_nonneg _).trans (hC t)
    have h₁ := mul_le_mul_of_nonneg_right hr.2.le (abs_nonneg d)
    rw [one_mul] at h₁
    exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h₁ hC₀))
      (abs_nonneg d)).trans_eq (by ring)
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun r _ => (hD r).hasDerivWithinAt) hB
  have hφ : φ 1 - φ 0 = (f s - f t) - d * g t := by simp [φ, d]; ring
  have hmul : d⁻¹ * (f s - f t) - g t = d⁻¹ * (φ 1 - φ 0) := by
    rw [hφ, mul_sub (d⁻¹) (f s - f t) (d * g t), ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [hmul, norm_mul, Real.norm_eq_abs, abs_inv]
  exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (abs_nonneg _))).trans_eq
    (by rw [pow_two]; field_simp [abs_ne_zero.mpr hn]; exact mul_comm _ _)

/-- A slice of a Schwartz test is smooth at every point. -/
private theorem timeSlice_contDiffAt (f : Q) (t : ℝ) (n : ℕ) (z : E) :
    ContDiffAt ℝ n (schwartzTimeSlice f t) z :=
  ((schwartzTimeSlice f t).smooth n).contDiffAt

/-- The Schwartz seminorms of the slices are Lipschitz in time, with constant the seminorm of
`∂_t φ`. -/
private theorem seminorm_timeSlice_sub_le (f : Q) (k n : ℕ) (s t : ℝ) :
    SchwartzMap.seminorm ℝ k n (schwartzTimeSlice f s - schwartzTimeSlice f t) ≤
      SchwartzMap.seminorm ℝ k n (∂_{τ} f) * |s - t| := by
  apply seminorm_le_of_weightedIterated_le _ k n (by positivity)
  intro z m
  change ‖‖z‖ ^ k * iteratedFDeriv ℝ n
    (⇑(schwartzTimeSlice f s) - ⇑(schwartzTimeSlice f t)) z m‖ ≤ _
  rw [iteratedFDeriv_sub_apply
    (timeSlice_contDiffAt f s n z) (timeSlice_contDiffAt f t n z), sub_apply,
    mul_sub]
  have h := norm_sub_le_of_hasDerivAt
    (fun r => (hasDerivAt_iteratedTimeSlice f r z m).const_mul (‖z‖ ^ k))
    (fun r => weighted_iteratedTimeSlice_le (∂_{τ} f) k n r z m) s t
  exact h.trans_eq (by ring)

/-- The difference quotients of the slices converge to the slice of `∂_t φ` at rate `|s − t|` in
every seminorm, with constant the seminorm of `∂²_t φ`. -/
private theorem seminorm_slope_timeSlice_sub_le (f : Q) (k n : ℕ) {s t : ℝ} (hst : s ≠ t) :
    SchwartzMap.seminorm ℝ k n (slope (schwartzTimeSlice f) t s -
      schwartzTimeSlice (∂_{τ} f) t) ≤ SchwartzMap.seminorm ℝ k n (∂_{τ} (∂_{τ} f)) * |s - t| := by
  apply seminorm_le_of_weightedIterated_le _ k n (by positivity)
  intro z m
  let a : ℝ := (s - t)⁻¹
  have hS : (⇑(slope (schwartzTimeSlice f) t s) : E → ℝ) =
      a • (⇑(schwartzTimeSlice f s) - ⇑(schwartzTimeSlice f t)) := by
    funext x
    simp [slope, a, smul_eq_mul]
  change ‖‖z‖ ^ k * iteratedFDeriv ℝ n
    (⇑(slope (schwartzTimeSlice f) t s) - ⇑(schwartzTimeSlice (∂_{τ} f) t)) z m‖ ≤ _
  rw [hS]
  change ‖‖z‖ ^ k * iteratedFDeriv ℝ n
    ((fun y => a • (schwartzTimeSlice f s y - schwartzTimeSlice f t y)) -
      ⇑(schwartzTimeSlice (∂_{τ} f) t)) z m‖ ≤ _
  rw [iteratedFDeriv_sub_apply
    (((timeSlice_contDiffAt f s n z).sub (timeSlice_contDiffAt f t n z)).const_smul a)
    (timeSlice_contDiffAt (∂_{τ} f) t n z)]
  have ha : iteratedFDeriv ℝ n (fun y : E =>
      a • (schwartzTimeSlice f s y - schwartzTimeSlice f t y)) z =
      a • iteratedFDeriv ℝ n (fun y => schwartzTimeSlice f s y - schwartzTimeSlice f t y) z :=
    iteratedFDeriv_const_smul_apply' (a := a)
      ((timeSlice_contDiffAt f s n z).sub (timeSlice_contDiffAt f t n z))
  have hb : iteratedFDeriv ℝ n (fun y => schwartzTimeSlice f s y - schwartzTimeSlice f t y) z =
      iteratedFDeriv ℝ n (schwartzTimeSlice f s) z -
        iteratedFDeriv ℝ n (schwartzTimeSlice f t) z :=
    iteratedFDeriv_sub_apply (timeSlice_contDiffAt f s n z) (timeSlice_contDiffAt f t n z)
  rw [ha, hb]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  let F (r : ℝ) := ‖z‖ ^ k * iteratedFDeriv ℝ n (schwartzTimeSlice f r) z m
  let G (r : ℝ) := ‖z‖ ^ k * iteratedFDeriv ℝ n (schwartzTimeSlice (∂_{τ} f) r) z m
  have h := slope_sub_le_of_secondDeriv
    (fun r => (hasDerivAt_iteratedTimeSlice f r z m).const_mul (‖z‖ ^ k))
    (fun r => (hasDerivAt_iteratedTimeSlice (∂_{τ} f) r z m).const_mul (‖z‖ ^ k))
    (fun r => weighted_iteratedTimeSlice_le (∂_{τ} (∂_{τ} f)) k n r z m) hst
  have he : ‖z‖ ^ k *
      (a * (iteratedFDeriv ℝ n (schwartzTimeSlice f s) z m -
        iteratedFDeriv ℝ n (schwartzTimeSlice f t) z m) -
          iteratedFDeriv ℝ n (schwartzTimeSlice (∂_{τ} f) t) z m) = a * (F s - F t) - G t := by
    dsimp only [F, G]
    ring
  rw [he]
  exact h.trans_eq (by ring)

/-- Slices vary continuously in the Schwartz topology. -/
theorem continuous_schwartzTimeSlice (f : Q) : Continuous (schwartzTimeSlice f) := by
  apply continuous_iff_continuousAt.2
  intro t
  apply (schwartz_withSeminorms ℝ E ℝ).tendsto_nhds _ _ |>.2
  rintro ⟨k, n⟩ ε hε
  have h : Tendsto (fun s : ℝ => SchwartzMap.seminorm ℝ k n (∂_{τ} f) * |s - t|)
      (𝓝 t) (𝓝 0) := by
    have hb := (((continuous_id : Continuous (id : ℝ → ℝ)).sub
      (continuous_const : Continuous (fun _ : ℝ => t))).abs.const_mul
      (SchwartzMap.seminorm ℝ k n (∂_{τ} f))).tendsto t
    simpa only [Pi.sub_apply, id_eq, sub_self, abs_zero, mul_zero] using hb
  filter_upwards [h.eventually (gt_mem_nhds hε)] with s hs
  exact (seminorm_timeSlice_sub_le f k n s t).trans_lt hs

/-- The time difference quotients converge in all phase Schwartz seminorms. -/
theorem tendsto_slope_schwartzTimeSlice (f : Q) (t : ℝ) :
    Tendsto (slope (schwartzTimeSlice f) t) (𝓝[≠] t) (𝓝 (schwartzTimeSlice (∂_{τ} f) t)) := by
  apply (schwartz_withSeminorms ℝ E ℝ).tendsto_nhds _ _ |>.2
  rintro ⟨k, n⟩ ε hε
  have h : Tendsto (fun s : ℝ => SchwartzMap.seminorm ℝ k n (∂_{τ} (∂_{τ} f)) * |s - t|)
      (𝓝 t) (𝓝 0) := by
    have hb := (((continuous_id : Continuous (id : ℝ → ℝ)).sub
      (continuous_const : Continuous (fun _ : ℝ => t))).abs.const_mul
      (SchwartzMap.seminorm ℝ k n (∂_{τ} (∂_{τ} f)))).tendsto t
    simpa only [Pi.sub_apply, id_eq, sub_self, abs_zero, mul_zero] using hb
  filter_upwards [self_mem_nhdsWithin, (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)]
    with s hst hs
  exact (seminorm_slope_timeSlice_sub_le f k n hst).trans_lt hs

/-- Continuous linear maps from Schwartz phase fields to a normed space
commute with the time derivative of a Schwartz spacetime test. -/
theorem hasDerivAt_schwartzTimeSlice_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : S →L[ℝ] F) (f : Q) (t : ℝ) :
    HasDerivAt (fun s => L (schwartzTimeSlice f s)) (L (schwartzTimeSlice (∂_{τ} f) t)) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((L.continuous.tendsto _).comp (tendsto_slope_schwartzTimeSlice f t)).congr ?_
  intro s
  simp [slope, Function.comp_apply]

/-- The lifted time test is continuously differentiable in its test norm. -/
theorem contDiff_schwartzTimeSlice_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : S →L[ℝ] F) (f : Q) :
    ContDiff ℝ 1 (fun t => L (schwartzTimeSlice f t)) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun t => (hasDerivAt_schwartzTimeSlice_comp L f t).differentiableAt,
      (L.continuous.comp (continuous_schwartzTimeSlice (∂_{τ} f))).congr fun t =>
        (hasDerivAt_schwartzTimeSlice_comp L f t).deriv.symm⟩


end KineticTheory.Boltzmann.AMUXY.JFA

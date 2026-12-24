import PDEResLib.ConvexIntegration.Scheme.LpScheme
import PDEResLib.ConvexIntegration.Transport.InitialData
import PDEResLib.ConvexIntegration.Transport.CorollaryTools
import PDEResLib.ConvexIntegration.Operators.DivergenceAlgebra
import PDEResLib.ConvexIntegration.Transport.SmoothFamilies

/-!
# Tools for convex-integration schemes with exact preservation

Shared by the schemes in which a step leaves the state unchanged at the times where the defect
vanishes (Modena–Székelyhidi 2019, Modena–Sattig 2020):

* `w1pNorm_mono_exponent`: `‖v‖_{W^{1,p}} ≤ ‖v‖_{W^{1,q}}` for `p ≤ q` on the torus;
* `initialState`: the initial classical solution `(ρ₀, u₀, residualDefect ρ₀ u₀)` attached to smooth
  data with time-independent mean and `div u₀ = 0`, and `exists_bound_initialDefect`;
* `Iq q₀ q`: the time sets `[0, 1]` for `q ≥ q₀`, `∅` otherwise (for increasing Sobolev exponents);
* `residual_timeProduct_eq_zero`: the residual of `χ(t) ρ̄(x)`, `u = 0` vanishes near `t = 0, 1`
  (non-uniqueness from zero initial data).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

section mono

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Assume `p ≤ q`, `v` is smooth, and `v` is periodic. Then `w1pNorm p v` is bounded above by
`w1pNorm q v`. -/
theorem w1pNorm_mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) {v : (ι → ℝ) → ι → ℝ}
    (hv : ContDiff ℝ ∞ v) (hper : IsPeriodic v) : w1pNorm p v ≤ w1pNorm q v := by
  rw [w1pNorm_eq_of_contDiff p (hv.of_le (by simp)), w1pNorm_eq_of_contDiff q (hv.of_le (by simp))]
  have h1 : (eLpNorm v p (vol ι)).toReal ≤ (eLpNorm v q (vol ι)).toReal :=
    ENNReal.toReal_mono (hper.eLpNorm_ne_top hv.continuous q)
      (eLpNorm_le_eLpNorm_of_le hpq hv.continuous.aestronglyMeasurable)
  have h2 : ∀ i, (eLpNorm (pd i v) p (vol ι)).toReal ≤ (eLpNorm (pd i v) q (vol ι)).toReal :=
    fun i => ENNReal.toReal_mono ((hper.pd i).eLpNorm_ne_top (continuous_pd hv (by simp) i) q)
      (eLpNorm_le_eLpNorm_of_le hpq (continuous_pd hv (by simp) i).aestronglyMeasurable)
  exact add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)

end mono

section initial

variable {n : ℕ} {ρ₀ : ℝ → (Fin (n + 1) → ℝ) → ℝ} {u₀ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- The initial state of the iteration. -/
noncomputable def initialState (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀)
    (hmean : ∀ t, ∫ x, ρ₀ t x ∂(vol (Fin (n + 1))) = ∫ x, ρ₀ 0 x ∂(vol (Fin (n + 1))))
    (hdiv : ∀ t x, div (u₀ t) x = 0) : ClassicalDefect (Fin (n + 1)) :=
  ⟨ρ₀, u₀, residualDefect ρ₀ u₀, isClassicalDefectSolution_residualDefect_of_mean hρ hu hmean hdiv⟩

/-- A bound on `‖R₀(t)‖_{L¹}` over `[0, 1]`. -/
theorem exists_bound_initialDefect (hρ : IsSmoothPeriodic ρ₀) (hu : IsSmoothPeriodic u₀) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (residualDefect ρ₀ u₀ t) 1 (vol (Fin (n + 1)))).toReal ≤ K := by
  have hs := isSmoothPeriodic_residualDefect hρ hu
  obtain ⟨K, hK0, hK⟩ := hs.exists_bound_nonneg 0 1
  refine ⟨K, hK0, fun t ht => ENNReal.toReal_le_of_le_ofReal hK0 ?_⟩
  rw [← PDEResLib.eLpNormWithoutMeasurability_eq (hs.continuous_slice t).aestronglyMeasurable]
  exact eLpNorm_le_of_forall_le (hK t ht)

end initial

/-- The sets `I q = [0,1]` for `q ≥ q₀`, `∅` otherwise. -/
def Iq (q₀ q : ℕ) : Set ℝ := {t | q₀ ≤ q ∧ t ∈ Icc (0 : ℝ) 1}

/-- `Iq q₀ q₀` equals `Icc (0 : ℝ) 1`. -/
theorem Iq_self (q₀ : ℕ) : Iq q₀ q₀ = Icc (0 : ℝ) 1 := by ext t; simp [Iq]

/-- `Iq q₀` is monotone. -/
theorem Iq_mono (q₀ : ℕ) : Monotone (Iq q₀) := fun _ _ h _ ht => ⟨ht.1.trans h, ht.2⟩

section timeProduct

variable {n : ℕ} {ρb : (Fin (n + 1) → ℝ) → ℝ}

/-- The residual of the data `ρ₀(t, x) = χ(t) ρ̄(x)`, `u₀ = 0` vanishes near `t = 0` and
`t = 1`. -/
theorem residual_timeProduct_eq_zero {t : ℝ} (ht : t < 1 / 4 ∨ 3 / 4 < t) :
    residual (timeProduct timeCutoff ρb) (fun _ _ => (0 : Fin (n + 1) → ℝ)) t = 0 := by
  funext x
  have hz : (fun y => timeProduct timeCutoff ρb t y • (0 : Fin (n + 1) → ℝ)) = fun _ => 0 := by
    funext y; simp
  simp only [residual, Pi.zero_apply]
  rw [hz, div_zero_fun, add_zero]
  unfold dt
  rcases ht with ht | ht
  · have hev : (fun s => timeProduct timeCutoff ρb s x) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [timeProduct, timeCutoff_eq_zero hs.le]
    rw [hev.deriv_eq, deriv_const]
  · have hev : (fun s => timeProduct timeCutoff ρb s x) =ᶠ[𝓝 t] fun _ => ρb x := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [timeProduct, timeCutoff_eq_one hs.le]
    rw [hev.deriv_eq, deriv_const]

end timeProduct

end ConvexIntegration

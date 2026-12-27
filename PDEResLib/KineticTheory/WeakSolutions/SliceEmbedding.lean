import PDEResLib.KineticTheory.Foundations.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

/-! # `L²ₓ · L^∞ₓ L²ᵥ ⊂ L²` on phase space

A phase function with velocity slices uniformly bounded in `L²ᵥ` becomes square integrable after
multiplication by a square-integrable function of position, for instance a decaying position weight
`(1 + |x|²)^{-r}` with `d < 4r`. This turns `L^∞ₓ L²ᵥ` bounds into the `L²` bounds needed by the
energy identities of this folder.

## Main results

* `memLp_two_mul_of_ae_eLpNorm_slice_le`: `g ∈ L²ₓ`, `‖f(x, ·)‖_{L²ᵥ} ≤ M` a.e. `⟹ g f ∈ L²`.
* `memLp_two_one_add_norm_sq_rpow_neg`: `(1 + |x|²)^{-r} ∈ L²(ℝᵈ)` for `d < 4r`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace KineticTheory

variable {d : ℕ}

/-- **`L²ₓ · L^∞ₓ L²ᵥ ⊂ L²`**: if `g ∈ L²(ℝᵈₓ)` and almost every velocity slice of `f` has
`L²ᵥ` norm at most `M < ∞`, then `(x, v) ↦ g(x) f(x, v)` is square integrable. -/
theorem memLp_two_mul_of_ae_eLpNorm_slice_le {g : Vel d → ℝ} (hg : MemLp g 2 volume)
    {f : Vel d × Vel d → ℝ} (hf : AEStronglyMeasurable f volume) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hslice : ∀ᵐ x ∂volume, eLpNorm (fun v => f (x, v)) 2 volume ≤ M) :
    MemLp (fun z : Vel d × Vel d => g z.1 * f z) 2 volume := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hgm : AEStronglyMeasurable (fun z : Vel d × Vel d => g z.1) volume :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top (hgm.mul hf)).2 ?_
  rw [h2]
  have hsq (x : Vel d) (v : Vel d) :
      ‖g x * f (x, v)‖ₑ ^ (2 : ℝ) = ‖g x‖ₑ ^ (2 : ℝ) * ‖f (x, v)‖ₑ ^ (2 : ℝ) := by
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  have hslice' : ∀ᵐ x ∂volume, ∫⁻ v, ‖f (x, v)‖ₑ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) := by
    filter_upwards [hslice, hf.prodMk_left] with x hx hfx
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' zero_lt_two, ← h2,
      ← eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hfx]
    exact ENNReal.rpow_le_rpow hx (by norm_num)
  have hmeas : AEMeasurable (fun z : Vel d × Vel d => ‖g z.1 * f z‖ₑ ^ (2 : ℝ))
      ((volume : Measure (Vel d)).prod volume) :=
    ((hgm.mul hf).enorm).pow_const _
  change ∫⁻ z, ‖g z.1 * f z‖ₑ ^ (2 : ℝ) ∂(volume : Measure (Vel d)).prod volume < ∞
  rw [lintegral_prod _ hmeas]
  calc ∫⁻ x, ∫⁻ v, ‖g (x, v).1 * f (x, v)‖ₑ ^ (2 : ℝ)
        = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * ∫⁻ v, ‖f (x, v)‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun x => ?_
          simp only [hsq]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two enorm_ne_top)
    _ ≤ ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) * M ^ (2 : ℝ) :=
          lintegral_mono_ae (hslice'.mono fun x hx => by gcongr)
    _ = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) * M ^ (2 : ℝ) :=
          lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two hM)
    _ < ∞ := by
          refine ENNReal.mul_lt_top ?_ (ENNReal.rpow_lt_top_of_nonneg zero_le_two hM)
          have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero
            ENNReal.ofNat_ne_top hg.eLpNorm_lt_top
          rwa [h2] at h

/-- `(1 + |x|²)^{-r}` is square integrable on `ℝᵈ` when `d < 4r`. -/
theorem memLp_two_one_add_norm_sq_rpow_neg {r : ℝ} (hr : (d : ℝ) < 4 * r) :
    MemLp (fun x : Vel d => (1 + ‖x‖ ^ 2) ^ (-r)) 2 volume := by
  have hc : Continuous fun x : Vel d => (1 + ‖x‖ ^ 2) ^ (-r) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x =>
      Or.inl (show (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 by positivity)
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  have hi := integrable_rpow_neg_one_add_norm_sq (E := Vel d) (μ := volume) (r := 4 * r)
    (by rwa [finrank_euclideanSpace_fin])
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  have hpos : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by positivity
  change (1 + ‖x‖ ^ 2) ^ (-(4 * r) / 2) = ((1 + ‖x‖ ^ 2) ^ (-r)) ^ 2
  rw [← Real.rpow_mul_natCast hpos]
  congr 1
  push_cast
  ring

end KineticTheory

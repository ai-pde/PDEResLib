import PDE.FunctionSpaces.SobolevSpace.SobolevOneDim
import PDE.Background.FunctionalAnalysis.DuBoisReymondL1Interval1D

/-!
# An integrable function with integrable weak derivative on `(0,T)` is a.e. a primitive

If `c, g ∈ L¹(0,T)` and `∫₀ᵀ φ' c = −∫₀ᵀ φ g` for every `φ ∈ C_c^∞((0,T))` (i.e. `g` is the
weak derivative of `c`), then there is a constant `α` with

  `c(t) = α + ∫₀ᵗ g(s) ds`   for a.e. `t ∈ [0,T]`

(`SobolevOneDim.ae_eq_const_add_integral_of_weak_deriv`). In particular `c` has an absolutely
continuous representative. Proof: the primitive `C(t) = ∫₀ᵗ g` has weak derivative `g`
(`SobolevOneDim.integral_primitive_mul_deriv`), so `c − C` has zero weak derivative and is a.e.
constant by the `L¹` du Bois-Reymond lemma.

This is the scalar statement behind Evans §5.9.2, Theorem 3 (`u ∈ L²(0,T;H¹₀)`,
`u' ∈ L²(0,T;H⁻¹)` ⟹ `t ↦ (u(t), v)_{L²}` is absolutely continuous for every `v ∈ H¹₀`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SobolevOneDim

/-- **Weak derivative in `L¹(0,T)` ⟹ a.e. equal to a primitive.** -/
theorem ae_eq_const_add_integral_of_weak_deriv {T : ℝ} (hT : 0 < T) {c g : ℝ → ℝ}
    (hc : IntegrableOn c (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ t in Icc 0 T, deriv φ t * c t = - ∫ t in Icc 0 T, φ t * g t) :
    ∃ α : ℝ, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), c t = α + ∫ s in (0:ℝ)..t, g s := by
  -- the extension of `g` by zero and its primitive
  set g₀ : ℝ → ℝ := (Ioo 0 T).indicator g with hg₀
  have hg₀int : Integrable g₀ := by
    rw [hg₀, integrable_indicator_iff measurableSet_Ioo]
    exact hg.mono_set Ioo_subset_Icc_self
  have hg₀0 : ∀ t, t ∉ Ioo 0 T → g₀ t = 0 := fun t ht => indicator_of_notMem ht g
  set C : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, g₀ s with hC
  have hCcont : Continuous C :=
    intervalIntegral.continuous_primitive (fun _ _ => hg₀int.intervalIntegrable) 0
  have hCint : IntegrableOn C (Ioo 0 T) :=
    hCcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  -- `c − C` has zero weak derivative on `(0,T)`
  have hq : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      ∫ x in Ioo 0 T, (c x - C x) * deriv φ x = 0 := by
    intro φ hφ hφc hφsupp
    have h1 := h φ hφ hφc hφsupp
    rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      integral_Ioc_eq_integral_Ioo] at h1
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have h2 := integral_primitive_mul_deriv hg₀int hg₀0 hφ1 hφsupp
    have h3 : ∫ x in Ioo 0 T, g₀ x * φ x = ∫ x in Ioo 0 T, φ x * g x := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      simp only [hg₀, indicator_of_mem hx, mul_comm]
    have hφ'cont : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
    have hφ'c : HasCompactSupport (deriv φ) := hφc.deriv
    obtain ⟨M, hM⟩ := hφ'cont.bounded_above_of_compact_support hφ'c
    have hcφ : IntegrableOn (fun x => c x * deriv φ x) (Ioo 0 T) := by
      have := Integrable.bdd_mul (hc.mono_set Ioo_subset_Icc_self) hφ'cont.aestronglyMeasurable
        (Eventually.of_forall hM)
      exact this.congr (Eventually.of_forall fun x => mul_comm _ _)
    have hCφ : IntegrableOn (fun x => C x * deriv φ x) (Ioo 0 T) := by
      have := Integrable.bdd_mul hCint hφ'cont.aestronglyMeasurable (Eventually.of_forall hM)
      exact this.congr (Eventually.of_forall fun x => mul_comm _ _)
    have hsplit : ∫ x in Ioo 0 T, (c x - C x) * deriv φ x
        = (∫ x in Ioo 0 T, c x * deriv φ x) - ∫ x in Ioo 0 T, C x * deriv φ x := by
      rw [← integral_sub hcφ hCφ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    have h1' : ∫ x in Ioo 0 T, c x * deriv φ x = -∫ x in Ioo 0 T, φ x * g x := by
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    rw [hsplit, h1', h2, h3]
    ring
  obtain ⟨k, hk⟩ := DuBoisReymond.ae_eq_const_of_integral_mul_deriv_eq_zero_of_integrableOn hT
    ((hc.mono_set Ioo_subset_Icc_self).sub hCint) hq
  refine ⟨k, ?_⟩
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hCeq : ∀ x ∈ Ioo 0 T, C x = ∫ s in (0:ℝ)..x, g s := by
    intro x hx
    simp only [hC]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le hx.1.le] at hs
    show (Ioo 0 T).indicator g s = g s
    exact indicator_of_mem (show s ∈ Ioo 0 T from ⟨hs.1, hs.2.trans_lt hx.2⟩) g
  filter_upwards [hk, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [← hCeq x hxI]
  rw [Pi.sub_apply] at hx
  linarith

end SobolevOneDim

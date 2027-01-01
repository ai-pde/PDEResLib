import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv

/-!
# Weak derivatives in one dimension: the Heaviside function

The Heaviside function `1_{(c, ∞)}` on `ℝ` has no weak derivative
(`PDEResLib.HasWeakLineDeriv volume Ω u 1 g`, `Ω : Opens ℝ`, direction `1`) on any open set
containing the jump `c`.

## Main results

* `PDEResLib.integral_Ioi_deriv_eq_neg`: `∫_{(c, ∞)} φ' = -φ(c)` for `φ ∈ C¹_c(ℝ; G)`.
* `PDEResLib.not_hasWeakLineDeriv_indicator_Ioi`: **the Heaviside function has no weak
  derivative** on an open set `Ω` containing `c`: a weak derivative `g` satisfies
  `∫ φ g = φ(c)` for all test functions `φ`, hence `g = 0` a.e. on `Ω \ {c}`, and then
  `φ(c) = ∫ φ g = 0` for every `φ`.

General jumps `G + 1_{(c, ∞)} F` (`PDEResLib.not_hasWeakLineDeriv_of_jump`) and the sign function
(`PDEResLib.not_hasWeakLineDeriv_sign`) reduce to this case by the product rule with a `C¹`
multiplier; they are in `Sobolev/Embeddings/Representatives/OneDimensional.lean`.
-/

open MeasureTheory TopologicalSpace Filter Topology Set Metric
open scoped ENNReal ContDiff Distributions

noncomputable section

namespace PDEResLib

/-- `∫_{(c, ∞)} φ' = -φ(c)` for `φ ∈ C¹_c(ℝ)`. -/
theorem integral_Ioi_deriv_eq_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {φ : ℝ → G} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (c : ℝ) :
    ∫ x in Ioi c, deriv φ x = -φ c := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c) (m := 0)
    (fun x _ ↦ (hφ.differentiable one_ne_zero x).hasDerivAt)
    ((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).integrableOn
    (hc.is_zero_at_infty.mono_left atTop_le_cocompact)
  rw [h, zero_sub]

/-- `∫ φ' 1_{(c, ∞)} = -φ(c)` for `φ ∈ C¹_c(ℝ)`, in the form of the weak derivative identity. -/
private theorem integral_fderiv_smul_indicator_Ioi {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (c : ℝ) :
    ∫ x, fderiv ℝ φ x 1 • (Ioi c).indicator (fun _ ↦ (1 : ℝ)) x = -φ c := by
  rw [← integral_Ioi_deriv_eq_neg hφ hc c, ← integral_indicator measurableSet_Ioi]
  congr 1 with x
  by_cases hx : x ∈ Ioi c <;> simp [hx]

/-- **The Heaviside function has no weak derivative** on an open set containing the jump. -/
theorem not_hasWeakLineDeriv_indicator_Ioi {Ω : Opens ℝ} {c : ℝ} (hc : c ∈ Ω) (g : ℝ → ℝ) :
    ¬ HasWeakLineDeriv volume Ω ((Ioi c).indicator fun _ ↦ (1 : ℝ)) 1 g := by
  intro h
  have key : ∀ {U : Opens ℝ}, U ≤ Ω → ∀ φ : 𝓓(U, ℝ), ∫ x in U, φ x • g x = φ c := fun hU φ ↦ by
    have := (h.mono hU).integral_fderiv_smul_eq φ
    rw [integral_fderiv_smul_indicator_Ioi (φ.contDiff.of_le (mod_cast le_top))
      φ.hasCompactSupport] at this
    rw [setIntegral_testFunction_smul_eq_integral]
    exact (neg_injective this).symm
  -- `g = 0` a.e. on `Ω \ {c}`, hence on `Ω`
  let U : Opens ℝ := Ω ⊓ ⟨{c}ᶜ, isOpen_compl_singleton⟩
  have hg : g =ᵐ[volume.restrict (U : Set ℝ)] 0 :=
    ae_eq_of_integral_testFunction_smul_eq (h.2.1.mono_set inf_le_left)
      (locallyIntegrable_zero.locallyIntegrableOn _) fun φ ↦ by
        rw [key inf_le_left, image_eq_zero_of_notMem_tsupport fun hx ↦ (φ.tsupport_subset hx).2 rfl]
        simp
  have hg' : g =ᵐ[volume.restrict (Ω : Set ℝ)] 0 := by
    have e : (U : Set ℝ) =ᵐ[volume] (Ω : Set ℝ) := sdiff_null_ae_eq_self (measure_singleton c)
    rwa [Measure.restrict_congr_set e] at hg
  obtain ⟨φ, hφΩ, hφc, hφ, -, hφ1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (Ω.isOpen.mem_nhds hc)
  have h1 := key le_rfl ⟨φ, hφ, hφc, hφΩ⟩
  rw [integral_congr_ae (g := 0) (hg'.mono fun x hx ↦ by simp [hx])] at h1
  exact one_ne_zero (hφ1.symm.trans (h1.symm.trans (by simp)))

end PDEResLib

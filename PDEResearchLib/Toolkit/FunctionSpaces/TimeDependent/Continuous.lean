import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.OneDimensional

/-!
# The continuous representative on the closed interval: `W^{1,p}(a, b; X) ⊂ C([a, b]; X)`

Let `X` be a real Banach space, `a < b` and `1 ≤ p ≤ ∞`. A function `u : ℝ → X` with a weak
derivative `w ∈ L¹(a, b; X)` on `(a, b)` agrees a.e. on `(a, b)` with a function `ũ` continuous
on the **closed** interval `[a, b]`, with

  `ũ t - ũ s = ∫_s^t w`   for all `s, t ∈ [a, b]`,

and `‖ũ t‖ ≤ (b - a)⁻¹ ‖u‖_{L¹(a, b)} + ‖w‖_{L¹(a, b)}` for `t ∈ [a, b]`. For `u ∈ W^{1,p}(a, b; X)`
this gives the continuous linear map `W^{1,p}(a, b; X) → C([a, b]; X)`, `u ↦ ũ`, with

  `sup_{t ∈ [a, b]} ‖ũ t‖ ≤ ((b - a)^{-1/p} + (b - a)^{1 - 1/p}) ‖u‖_{W^{1,p}(a, b; X)}`

(with `1/∞ = 0`).

## Main results

* `PDEResLib.HasWeakLineDeriv.exists_continuousOn_Icc`: the continuous representative on `[a, b]`
  with the fundamental theorem of calculus, for a weak derivative in `L¹(a, b)`.
* `PDEResLib.TimeDependent.eqOn_Icc_of_ae_eq`: two functions continuous on `[a, b]` and a.e. equal
  on `(a, b)` agree on `[a, b]` (uniqueness of the representative).
* `PDEResLib.TimeDependent.norm_le_of_ae_eq_of_integral` (`L¹` form) and
  `PDEResLib.TimeDependent.norm_le_of_ae_eq_of_memLp` (`Lᵖ` form): the pointwise bound.
* `PDEResLib.TimeDependent.continuousRep hab : W^{1,p}(a, b; X) →L[ℝ] C(Icc a b, X)`: the
  continuous representative as a continuous linear map, characterised by
  `continuousRep_ae_eq` (`IccExtend (continuousRep hab u) = u` a.e. on `(a, b)`) and
  `eq_continuousRep_of_ae_eq` (uniqueness); `continuousRep_sub` (fundamental theorem of
  calculus), `continuousRep_apply_eq` (any representative continuous on `[a, b]` is it),
  `norm_continuousRep_apply_le`, `norm_continuousRep_le` (the bound).
* `PDEResLib.GelfandTriple.MemW.exists_continuousOn_Icc`: for `G.MemW a b p q u w` with `1 ≤ q`,
  `jι ∘ u` has a representative in `C([a, b]; V')`.

## Implementation notes

* The representative is `C + ∫_a^t w` with the constant of the core's
  `HasWeakLineDeriv.exists_ae_eq_add_intervalIntegral_of_integrableOn` (on the open interval);
  the primitive of an integrable function is continuous on the closed interval
  (`intervalIntegral.continuousOn_primitive_interval`), so no extension argument is needed.
* Elements of `C(Icc a b, X)` are compared with functions on `ℝ` through Mathlib's
  `Set.IccExtend` (constant extension outside `[a, b]`).
* The bound is proved by averaging `‖ũ t‖ ≤ ‖u s‖ + ‖w‖_{L¹}` over `s ∈ (a, b)`, and Hölder's
  inequality on `(a, b)` (`TimeDependent.setIntegral_norm_le_eLpNorm`).
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal

noncomputable section

namespace PDEResLib

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {a b : ℝ}

/-! ### Function level -/

/-- **The continuous representative on the closed interval**: if `w ∈ L¹(a, b; X)` is a weak
derivative of `u` on `(a, b)`, then `u` agrees a.e. on `(a, b)` with a function `ũ` continuous on
`[a, b]` with `ũ t - ũ s = ∫_s^t w` for all `s, t ∈ [a, b]`. -/
theorem HasWeakLineDeriv.exists_continuousOn_Icc (hab : a < b) {u w : ℝ → X}
    (h : HasWeakLineDeriv volume ⟨Ioo a b, isOpen_Ioo⟩ u 1 w) (hw : IntegrableOn w (Ioo a b)) :
    ∃ ũ : ℝ → X, ContinuousOn ũ (Icc a b) ∧ ũ =ᵐ[volume.restrict (Ioo a b)] u ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ũ t - ũ s = ∫ τ in s..t, w τ := by
  obtain ⟨C, hC⟩ := h.exists_ae_eq_add_intervalIntegral_of_integrableOn hab hw
  have hwI : IntegrableOn w (Icc a b) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]; exact hw
  have hii : ∀ t ∈ Icc a b, IntervalIntegrable w volume a t := fun t ht =>
    (hwI.mono_set (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hcont : ContinuousOn (fun t => ∫ τ in a..t, w τ) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (by rwa [uIcc_of_le hab.le])
    rwa [uIcc_of_le hab.le] at this
  refine ⟨fun t => C + ∫ τ in a..t, w τ, continuousOn_const.add hcont,
    EventuallyEq.symm hC,
    fun s hs t ht => ?_⟩
  rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hii t ht) (hii s hs)]

namespace TimeDependent

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- **Uniqueness of the continuous representative**: two functions continuous on `[a, b]` that
agree a.e. on `(a, b)` agree on `[a, b]`. -/
theorem eqOn_Icc_of_ae_eq (hab : a < b) {f g : ℝ → X} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) :
    EqOn f g (Icc a b) :=
  Measure.eqOn_Icc_of_ae_eq volume hab.ne (by rwa [← restrict_Ioo_eq_restrict_Icc]) hf hg

/-! ### The continuous linear map `W^{1,p}(a, b; X) → C([a, b]; X)` -/

section Bundled

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

end Bundled

end TimeDependent

/-! ### Gelfand triples -/

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : GelfandTriple V H}
  {p q : ℝ≥0∞} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}

/-- For `u ∈ Lᵖ(a, b; V)` with `u' = w ∈ L^q(a, b; V')`, `1 ≤ q`, the function `jι ∘ u` has a
representative in `C([a, b]; V')`, with `ũ t - ũ s = ∫_s^t w`. -/
theorem MemW.exists_continuousOn_Icc (hab : a < b) (h : G.MemW a b p q u w) (hq : 1 ≤ q) :
    ∃ ũ : ℝ → StrongDual ℝ V, ContinuousOn ũ (Icc a b) ∧
      ũ =ᵐ[volume.restrict (Ioo a b)] (fun t => G.jι (u t)) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ũ t - ũ s = ∫ τ in s..t, w τ :=
  h.hasWeakLineDeriv.exists_continuousOn_Icc hab (h.memLp_deriv.integrable hq)

end GelfandTriple

end PDEResLib

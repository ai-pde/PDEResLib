import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Truncation

/-!
# Weak differentials of maxima and minima on both sides of the interface

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and `Ω ⊆ E`
open. `Sobolev/Calculus/Truncation.lean` computes `D max(u, v) = Du` on `{v ≤ u}` and `Dv`
on `{u < v}` (`PDEResLib.HasWeakFDeriv.max`). This file adds the symmetric piecewise form: weak
differentials of two functions agree a.e. where the functions agree, so `D max(u, v) = Du` a.e. on
`{v ≤ u}` **and** `D max(u, v) = Dv` a.e. on `{u ≤ v}`, both closed sets (the lattice form of
"the piecewise gradient of a continuous piecewise-`C¹` function is its weak gradient", Evans §5.2,
Problem 3).

## Main results

* `PDEResLib.HasWeakFDeriv.ae_eq_of_eq`: `Du = Dv` a.e. on `{u = v}`.
* `PDEResLib.MemWkp.ae_weakFDeriv_max`, `PDEResLib.MemWkp.ae_weakFDeriv_min`: the piecewise
  formulas for `u, v ∈ W^{1,p}(Ω)`, any `p`.
-/

open MeasureTheory TopologicalSpace Filter Set

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {u v : E → ℝ} {Du Dv : E → E →L[ℝ] ℝ}

/-- **Weak differentials agree where the functions agree**: if `Du`, `Dv` are weak differentials
of `u, v : E → ℝ` on `Ω`, then `Du = Dv` a.e. on `{u = v}` (Stampacchia's theorem for `u - v`). -/
theorem HasWeakFDeriv.ae_eq_of_eq (hu : HasWeakFDeriv μ Ω u Du) (hv : HasWeakFDeriv μ Ω v Dv) :
    ∀ᵐ x ∂μ.restrict Ω, u x = v x → Du x = Dv x := by
  filter_upwards [(hu.sub hv).ae_eq_zero_of_eq 0] with x hx hxe
  exact sub_eq_zero.1 (hx (by simp [hxe]))

variable {p : ENNReal}

/-- **The weak differential of a maximum, both sides**: for `u, v ∈ W^{1,p}(Ω)`,
`D max(u, v) = Du` a.e. on `{v ≤ u}` and `D max(u, v) = Dv` a.e. on `{u ≤ v}`. -/
theorem MemWkp.ae_weakFDeriv_max (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω p 1 v) :
    ∀ᵐ x ∂μ.restrict Ω,
      (v x ≤ u x → weakFDeriv μ Ω (fun y => Max.max (u y) (v y)) x = weakFDeriv μ Ω u x) ∧
      (u x ≤ v x → weakFDeriv μ Ω (fun y => Max.max (u y) (v y)) x = weakFDeriv μ Ω v x) := by
  filter_upwards [hu.weakFDeriv_max hv, (hu.hasWeakFDeriv_weakFDeriv le_rfl).ae_eq_of_eq
    (hv.hasWeakFDeriv_weakFDeriv le_rfl)] with x hx he
  rw [hx]
  refine ⟨fun h => if_pos h, fun h => ?_⟩
  split_ifs with h'
  · exact he (le_antisymm h h')
  · rfl

/-- **The weak differential of a minimum, both sides**: for `u, v ∈ W^{1,p}(Ω)`,
`D min(u, v) = Du` a.e. on `{u ≤ v}` and `D min(u, v) = Dv` a.e. on `{v ≤ u}`. -/
theorem MemWkp.ae_weakFDeriv_min (hu : MemWkp μ Ω p 1 u) (hv : MemWkp μ Ω p 1 v) :
    ∀ᵐ x ∂μ.restrict Ω,
      (u x ≤ v x → weakFDeriv μ Ω (fun y => Min.min (u y) (v y)) x = weakFDeriv μ Ω u x) ∧
      (v x ≤ u x → weakFDeriv μ Ω (fun y => Min.min (u y) (v y)) x = weakFDeriv μ Ω v x) := by
  filter_upwards [hu.weakFDeriv_min hv, (hu.hasWeakFDeriv_weakFDeriv le_rfl).ae_eq_of_eq
    (hv.hasWeakFDeriv_weakFDeriv le_rfl)] with x hx he
  rw [hx]
  refine ⟨fun h => if_pos h, fun h => ?_⟩
  split_ifs with h'
  · exact he (le_antisymm h' h)
  · rfl

end PDEResLib

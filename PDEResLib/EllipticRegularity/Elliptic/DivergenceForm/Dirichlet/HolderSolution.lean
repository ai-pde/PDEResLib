import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.DeGiorgi.Holder
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Dirichlet.Existence

/-!
# The Dirichlet problem: existence, uniqueness and Hölder continuity

On a bounded open set `Ω ⊆ ℝᵈ` the equation `−∇·(A ∇u) + b·∇u = f − ∇·F` with bounded measurable
coefficients, `f ∈ L^q(Ω)` with `q > d/2` and `F ∈ L^s(Ω)` with `s > d`, and boundary values
`g ∈ H¹(Ω)`, has one and only one weak solution, and it is locally Hölder continuous in `Ω`.

## Main results

* `exists_holder_isWeakSolution_dirichlet`: the well-posedness of the Dirichlet problem.

## Implementation notes

The Hölder exponent depends only on the dimension, on `q` and `s`, and on the ellipticity constants.
The boundary condition is `u − g ∈ H¹₀(Ω)`. Nothing is assumed about the boundary of `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

/-- **The Dirichlet problem with bounded measurable coefficients**: for every bounded open set
`Ω ⊆ ℝᵈ` and `g ∈ H¹(Ω)` there is a weak solution `u` of `−∇·(A ∇u) + b·∇u = f − ∇·F` with
`u − g ∈ H¹₀(Ω)`, which is Hölder continuous near every point of `Ω`, and every other weak solution
with these boundary values is a.e. equal to `u`. -/
theorem exists_holder_isWeakSolution_dirichlet (d : ℕ+) {q s : ℝ≥0} (hq : 1 < q)
    (hdq : (d : ℝ) < 2 * q) (hs : 2 ≤ s) (hds : (d : ℝ) < s) {lam : ℝ} (hlam : 0 < lam)
    (Lam : ℝ) :
    ∃ α : ℝ≥0, 0 < α ∧ ∀ Ω : Opens (EuclideanSpace ℝ (Fin d)),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f g : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), IsEllipticCoeff Ω lam Lam A →
      AEStronglyMeasurable b (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖b x‖ ≤ B) →
      MemLp f q (volume.restrict Ω) → MemLp F s (volume.restrict Ω) → MemWkp volume Ω 2 1 g →
        ∃ u : EuclideanSpace ℝ (Fin d) → ℝ, IsWeakSolution Ω A b f F u ∧
          MemWkpZero volume Ω 2 1 (fun x ↦ u x - g x) ∧
          (∀ x ∈ Ω, ∃ C : ℝ≥0, ∃ r > 0, HolderOnWith C α u (ball x r)) ∧
          ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, IsWeakSolution Ω A b f F v →
            MemWkpZero volume Ω 2 1 (fun x ↦ v x - g x) →
              v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] u := by
  obtain ⟨α, hα, hreg⟩ :=
    exists_locally_holder_representative_of_isWeakSolution_of_data d hq hdq hs hds hlam Lam
  obtain ⟨p, S, hpq, hθ, hS⟩ := exists_sobolev_dual d hq hdq
  refine ⟨α, hα, fun Ω hΩ A b F f g B hA hb hB hf hF hg ↦ ?_⟩
  have hΩt : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := hΩ.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hΩt
  have hF2 : MemLp F 2 (volume.restrict Ω) := hF.mono_exponent (by exact_mod_cast hs)
  -- the embedding of `H¹₀(Ω)` in the dual space of `L^q(Ω)`
  set c : ℝ≥0∞ := S * volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ^
    (1 / (d : ℝ) + 1 / 2 - 1 / (q : ℝ))
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg hθ hΩt)
  have hS' (v : EuclideanSpace ℝ (Fin d) → ℝ) (hv : MemWkpZero volume Ω 2 1 v) :
      eLpNorm v p (volume.restrict Ω) ≤ c.toNNReal * (eLpNorm v 2 (volume.restrict Ω) +
        eLpNorm (weakFDeriv volume Ω v) 2 (volume.restrict Ω)) := by
    rw [ENNReal.coe_toNNReal hc]
    refine (hS Ω hΩt v hv Ω ?_).trans (mul_le_mul' le_rfl le_add_self)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx'
    exact absurd hx hx'
  obtain ⟨u, hu, hug⟩ := exists_isWeakSolution_sub_memWkpZero hS' hΩ hA hb hB hf hF2 hg
  obtain ⟨w, huw, hw⟩ := hreg Ω A b F f u B hu hA hb hB hf hF
  refine ⟨w, hu.congr_ae huw, hug.congr_ae (huw.mono fun x hx ↦ congrArg (· - g x) hx), hw,
    fun v hv hvg ↦ ?_⟩
  refine (hv.ae_eq_of_memWkpZero_sub hΩt hu hA hb hB ?_).trans huw
  refine (hvg.sub hug).congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.sub_apply]
  ring

end EllipticRegularity

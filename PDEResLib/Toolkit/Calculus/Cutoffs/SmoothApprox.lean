import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Uniform approximation by smooth maps on compact sets

A continuous map from a compact subset `K` of a real normed space into a finite-dimensional
real normed space is uniformly approximable on `K` by `C^∞` maps defined on the whole space.

## Main results

* `PDEResLib.smoothRestrict K`: restrictions to `K` of `C^∞` real functions, as a subalgebra of
  `C(K, ℝ)`; it separates points (`PDEResLib.smoothRestrict_separatesPoints`).
* `PDEResLib.exists_contDiff_near_real`: scalar smooth approximation on a compact set.
* `PDEResLib.exists_contDiff_near`: the same for maps into a finite-dimensional space.

## Implementation notes

The proof uses Stone–Weierstrass: restrictions of smooth real functions form a subalgebra of
`C(K, ℝ)`, and continuous linear functionals (Hahn–Banach) separate the points of `K`.
Vector-valued maps are handled one coordinate at a time in a basis of the target. This replaces
mollification in Evans' proof of Brouwer's theorem (`FixedPoint/Brouwer/Ball.lean`) and gives the
density step of the sphere surface measure (`Sobolev/Domains/Boundary/Sphere.lean`).
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restrictions to `K` of smooth real functions on `E`, as a subalgebra of `C(K, ℝ)`. -/
def smoothRestrict (K : Set E) : Subalgebra ℝ C(K, ℝ) where
  carrier := {h | ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ ∀ x : K, h x = G x}
  mul_mem' := by
    rintro a b ⟨G, hG, ha⟩ ⟨H, hH, hb⟩
    exact ⟨fun x => G x * H x, hG.mul hH, fun x => by simp [ha, hb]⟩
  add_mem' := by
    rintro a b ⟨G, hG, ha⟩ ⟨H, hH, hb⟩
    exact ⟨fun x => G x + H x, hG.add hH, fun x => by simp [ha, hb]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, contDiff_const, fun x => by simp⟩

/-- Restrictions of smooth functions to the compact set separate its points. -/
theorem smoothRestrict_separatesPoints (K : Set E) : (smoothRestrict K).SeparatesPoints := by
  intro x y hxy
  have hne : ‖(x : E) - y‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact fun h => hxy (Subtype.ext h)
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ ((x : E) - y) hne
  refine ⟨fun z => g z, ⟨⟨fun z : K => g z, by fun_prop⟩, ⟨fun z => g z, g.contDiff,
    fun z => rfl⟩, rfl⟩, ?_⟩
  intro h
  simp only at h
  rw [← sub_eq_zero, ← map_sub, hg] at h
  exact hne (by exact_mod_cast h)

/-- **Scalar smooth approximation.** -/
theorem exists_contDiff_near_real {K : Set E} (hK : IsCompact K) {f : E → ℝ}
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ ∀ x ∈ K, ‖G x - f x‖ < ε := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨⟨h, G, hG, hhG⟩, hh⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints (smoothRestrict K)
      (smoothRestrict_separatesPoints K) (K.restrict f) (continuousOn_iff_continuous_restrict.mp hf)
      ε hε
  refine ⟨G, hG, fun x hx => ?_⟩
  have := hh ⟨x, hx⟩
  change |h ⟨x, hx⟩ - f x| < ε at this
  simpa [hhG] using this

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Smooth approximation.** A continuous map on a compact set `K ⊆ E` with values in a
finite-dimensional space is uniformly `ε`-close on `K` to a `C^∞` map `E → F`. -/
theorem exists_contDiff_near {K : Set E} (hK : IsCompact K) {f : E → F}
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  classical
  set b := Module.finBasis ℝ F
  set S : ℝ := ∑ i, ‖b i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  set η : ℝ := ε / (S + 1) with hη
  have hη0 : 0 < η := by positivity
  have hcoord : ∀ i, ContinuousOn (fun x => b.coord i (f x)) K := fun i =>
    (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp_continuousOn hf
  choose G hG hGK using fun i => exists_contDiff_near_real hK (hcoord i) hη0
  refine ⟨fun x => ∑ i, G i x • b i, ContDiff.sum fun i _ => (hG i).smul contDiff_const,
    fun x hx => ?_⟩
  have hfx : f x = ∑ i, b.coord i (f x) • b i := by
    simp only [Module.Basis.coord_apply]
    exact (b.sum_repr (f x)).symm
  rw [hfx, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  calc ‖∑ i, (G i x - b.coord i (f x)) • b i‖
      ≤ ∑ i, ‖(G i x - b.coord i (f x)) • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, η * ‖b i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hGK i x hx).le (norm_nonneg _)
    _ = η * S := by rw [hS, Finset.mul_sum]
    _ < ε := by
        rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

end PDEResLib

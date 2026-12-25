import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import PDE.FunctionSpaces.SobolevSpace.LpFunctionSpaces

/-!
# Existence of smooth cutoff functions (Evans §5.10, Problem 5)

If `V ⊂⊂ U` are open subsets of `ℝᵈ` (`closure V` compact and contained in `U`), there is a test
function `ζ ∈ C_c^∞(U)` with `0 ≤ ζ ≤ 1` and `ζ ≡ 1` on `V` (`Sobolev.exists_cutoff_of_subset`).
Since `tsupport ζ` is a compact subset of `U`, `ζ` vanishes near `∂U`.

The proof uses the smooth Urysohn lemma `exists_contMDiffMap_zero_one_of_isClosed` on the
intermediate open set `W` with `closure V ⊆ W`, `closure W ⊆ U` compact.
-/

open Set
open scoped Manifold ContDiff

namespace Sobolev

variable {d : ℕ+}

/-- **Smooth cutoff functions**: for open `V ⊂⊂ U ⊆ ℝᵈ` there is `ζ ∈ C_c^∞(U)`, `0 ≤ ζ ≤ 1`,
with `ζ = 1` on `V`. -/
theorem exists_cutoff_of_subset {U V : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ ζ : (Fin d → ℝ) → ℝ, ζ ∈ Cc_inftyU d U ∧ EqOn ζ 1 V ∧ ∀ x, ζ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨W, hW, hVW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hVc hU hVU
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (𝓘(ℝ, Fin d → ℝ)) (M := Fin d → ℝ) (n := (⊤ : ℕ∞)) hW.isClosed_compl isClosed_closure
    (disjoint_compl_left_iff_subset.mpr hVW)
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun x hx => hf1 (subset_closure hx), hf01⟩
  · -- compact support: `support f ⊆ W`, so `tsupport f ⊆ closure W`
    refine hWc.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    by_contra hxW
    exact hx (hf0 hxW)
  · -- `tsupport f ⊆ closure W ⊆ U`
    refine (closure_mono ?_).trans hWU
    intro x hx
    by_contra hxW
    exact hx (hf0 hxW)
  · exact contMDiff_iff_contDiff.mp f.contMDiff

end Sobolev

namespace Sobolev

variable {d : ℕ+}

/-- **Compact neighbourhoods and cutoffs for compact `V ⊆ U`** (Evans (1st ed.) §5, Problem 2):
for a compact set `V` inside an open set `U ⊆ ℝᵈ` there is a compact `V₁` with
`V ⊆ V₁° ⊆ V₁ ⊆ U` and a test function `φ ∈ C_c^∞(U)`, `0 ≤ φ ≤ 1`, with `φ = 1` on `V` and
`φ = 0` outside `V₁` (indeed `tsupport φ ⊆ V₁`). -/
theorem exists_compact_nhd_and_cutoff {U V : Set (Fin d → ℝ)} (hU : IsOpen U) (hV : IsCompact V)
    (hVU : V ⊆ U) :
    ∃ V₁ : Set (Fin d → ℝ), IsCompact V₁ ∧ V ⊆ interior V₁ ∧ V₁ ⊆ U ∧
      ∃ φ : (Fin d → ℝ) → ℝ, φ ∈ Cc_inftyU d U ∧ EqOn φ 1 V ∧ tsupport φ ⊆ V₁ ∧
        (∀ x, x ∉ V₁ → φ x = 0) ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨W, hW, hVW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hV hU hVU
  -- smooth Urysohn: `f = 0` on the closed set `Wᶜ`, `f = 1` on the closed set `V`
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (𝓘(ℝ, Fin d → ℝ)) (M := Fin d → ℝ) (n := (⊤ : ℕ∞)) hW.isClosed_compl hV.isClosed
    (disjoint_compl_left_iff_subset.mpr hVW)
  have hsupp : tsupport f ⊆ closure W := by
    refine closure_mono ?_
    intro x hx
    by_contra hxW
    exact hx (hf0 hxW)
  refine ⟨closure W, hWc, hVW.trans (interior_maximal subset_closure hW), hWU, f,
    ⟨hWc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hWU,
      contMDiff_iff_contDiff.mp f.contMDiff⟩,
    fun x hx => hf1 hx, hsupp, fun x hx => ?_, hf01⟩
  exact image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)

end Sobolev

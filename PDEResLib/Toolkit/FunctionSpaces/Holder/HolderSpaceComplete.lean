import Mathlib.Algebra.Order.Ring.Star
import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderNormAlgebra

/-!
# Completeness of the Hölder space `C^{0,γ}`

Evans, *PDE*, §5.1, Theorem 1 in the case `k = 0`: the Hölder space `C^{0,γ}` is complete
(`SobolevClassical.holder_space_complete`, sequential form of completeness for the Hölder norm
`HolderSpace.holderENorm`).

Split from the Evans Chapter 5 collation; see
`PDE.FunctionSpaces.SobolevSpace.EvansChapter5Index` for the inventory.
-/

open Set Filter Topology Bornology
open scoped ENNReal NNReal

namespace SobolevClassical

/-! ## §5.1 Hölder spaces -/

section Holder

open HolderSpace

/-- **Evans §5.1, Theorem 1 (Hölder spaces as function spaces).**
*The space of functions `C^{k,γ}(Ū)` is a Banach space.*

Stated here for `k = 0`, in the sequential form of completeness for the norm
`‖u‖_{C^{0,γ}(A)} = ‖u‖_{C(A)} + [u]_{C^{0,γ}(A)}` (`HolderSpace.holderENorm`): every Cauchy
sequence of functions with finite `C^{0,γ}(A)` norm converges in that norm to a function with
finite `C^{0,γ}(A)` norm.  The library has no `C^{k,γ}` norm for `k ≥ 1`. -/
theorem holder_space_complete {X : Type*} [MetricSpace X] (A : Set X) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (u : ℕ → X → ℝ) (hfin : ∀ n, holderENorm γ (u n) A ≠ ⊤)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      holderENorm γ (u m - u n) A ≤ ε) :
    ∃ v : X → ℝ, holderENorm γ v A ≠ ⊤ ∧
      Tendsto (fun n ↦ holderENorm γ (u n - v) A) atTop (𝓝 0) := by
  have hlim (x : X) : ∃ l : ℝ, x ∈ A → Tendsto (fun n ↦ u n x) atTop (𝓝 l) := by
    by_cases hx : x ∈ A
    · refine (cauchySeq_tendsto_of_complete (EMetric.cauchySeq_iff.2 fun ε hε ↦ ?_)).imp
        fun _ h _ ↦ h
      obtain ⟨δ, hδ, hδε⟩ := exists_between hε
      obtain ⟨N, hN⟩ := hcauchy δ hδ
      refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ hδε⟩
      rw [eDist_eq_eNorm_sub]
      exact (le_supENorm (u := u m - u n) hx).trans (supENorm_le_holderENorm.trans (hN m hm n hn))
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose v hv using hlim
  -- the key estimate: `‖u m - v‖ ≤ 2ε` for `m` large
  have hkey (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, holderENorm γ (u m - v) A ≤ ε + ε := by
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm ↦ add_le_add (supENorm_le fun x hx ↦ ?_)
      (holderSeminorm_le fun x hx y hy hxy ↦ ?_)⟩
    · refine le_of_tendsto (tendsto_const_nhds.sub (hv x hx)).eNorm ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (le_supENorm (u := u m - u n) hx).trans (supENorm_le_holderENorm.trans (hN m hm n hn))
    · refine le_of_tendsto (ENNReal.Tendsto.div_const ((tendsto_const_nhds.sub (hv x hx)).edist
        (tendsto_const_nhds.sub (hv y hy)))
        (Or.inr (ENNReal.rpow_pos_of_nonneg (edist_pos.mpr hxy) hγ0).ne')) ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (le_holderSeminorm (u := u m - u n) hx hy hxy).trans
        (holderSeminorm_le_holderENorm.trans (hN m hm n hn))
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hkey 1 zero_lt_one
    have hle := holderENorm_sub_le (γ := γ) (u := u N) (v := u N - v) (A := A)
    rw [show (fun x ↦ u N x - (u N - v) x) = v by funext x; simp] at hle
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨hfin N, ne_top_of_le_ne_top (by simp) (hN N le_rfl)⟩) hle
  · rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := hkey (ε / 2) (ENNReal.half_pos hε.ne')
    exact ⟨N, fun n hn ↦ (hN n hn).trans_eq (ENNReal.add_halves ε)⟩

end Holder

end SobolevClassical

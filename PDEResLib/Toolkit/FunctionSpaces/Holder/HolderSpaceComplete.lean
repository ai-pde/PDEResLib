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
theorem holder_space_complete {X : Type*} [MetricSpace X] (A : Set X) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (u : ℕ → X → ℝ) (hfin : ∀ n, holderENorm γ (u n) A ≠ ⊤)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      holderENorm γ (u m - u n) A ≤ ε) :
    ∃ v : X → ℝ, holderENorm γ v A ≠ ⊤ ∧
      Tendsto (fun n => holderENorm γ (u n - v) A) atTop (𝓝 0) := by
  -- pointwise bounds extracted from the Cauchy hypothesis
  have hpt : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ A,
      ‖u m x - u n x‖ₑ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    exact (le_supENorm (u := u m - u n) hx).trans
      (supENorm_le_holderENorm.trans (hN m hm n hn))
  have hsem : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      edist (u m x - u n x) (u m y - u n y) / edist x y ^ γ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn x hx y hy hxy => ?_⟩
    exact (le_holderSeminorm (u := u m - u n) hx hy hxy).trans
      (holderSeminorm_le_holderENorm.trans (hN m hm n hn))
  -- pointwise Cauchy on `A`, hence pointwise convergent
  have hlim : ∀ x, ∃ l : ℝ, x ∈ A → Tendsto (fun n => u n x) atTop (𝓝 l) := by
    intro x
    by_cases hx : x ∈ A
    · have hc : CauchySeq (fun n => u n x) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hpt (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
        refine ⟨N, fun m hm n hn => ?_⟩
        have h := hN m hm n hn x hx
        rw [← eDist_eq_eNorm_sub, edist_le_ofReal (half_pos hε).le] at h
        linarith
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose v hv using hlim
  -- the key estimate: `‖u m - v‖ ≤ 2ε` for `m` large
  have hkey : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, holderENorm γ (u m - v) A ≤ ε + ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hpt ε hε
    obtain ⟨N₂, hN₂⟩ := hsem ε hε
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have hm₁ : N₁ ≤ m := le_of_max_le_left hm
    have hm₂ : N₂ ≤ m := le_of_max_le_right hm
    unfold holderENorm
    refine add_le_add ?_ ?_
    · refine supENorm_le fun x hx => ?_
      show ‖u m x - v x‖ₑ ≤ ε
      have ht : Tendsto (fun n => ‖u m x - u n x‖ₑ) atTop (𝓝 ‖u m x - v x‖ₑ) :=
        (tendsto_const_nhds.sub (hv x hx)).eNorm
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N₁] with n hn
      exact hN₁ m hm₁ n hn x hx
    · refine holderSeminorm_le fun x hx y hy hxy => ?_
      show edist (u m x - v x) (u m y - v y) / edist x y ^ γ ≤ ε
      have he0 : edist x y ^ γ ≠ 0 :=
        (ENNReal.rpow_pos (edist_pos.mpr hxy) (edist_ne_top x y)).ne'
      have heT : edist x y ^ γ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hγ0.le (edist_ne_top x y)
      rw [ENNReal.div_le_iff he0 heT]
      have ht : Tendsto (fun n => edist (u m x - u n x) (u m y - u n y)) atTop
          (𝓝 (edist (u m x - v x) (u m y - v y))) :=
        (tendsto_const_nhds.sub (hv x hx)).edist (tendsto_const_nhds.sub (hv y hy))
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N₂] with n hn
      exact (ENNReal.div_le_iff he0 heT).mp (hN₂ m hm₂ n hn x hx y hy hxy)
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hkey 1 zero_lt_one
    have h1 := hN N le_rfl
    have hv' : v = fun x => u N x - (u N - v) x := by
      funext x; simp
    have hle : holderENorm γ v A ≤ holderENorm γ (u N) A + holderENorm γ (u N - v) A := by
      conv_lhs => rw [hv']
      exact holderENorm_sub_le
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨hfin N, ne_top_of_le_ne_top (by simp) h1⟩) hle
  · rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := hkey (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨N, fun n hn => ?_⟩
    calc holderENorm γ (u n - v) A ≤ ε / 2 + ε / 2 := hN n hn
      _ = ε := ENNReal.add_halves ε

end Holder

end SobolevClassical

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Dyadic

/-!
# Low-frequency cutoffs converge to the identity in the Schwartz topology

For a dyadic cutoff `χ` and a Schwartz function `φ`,

  `χ(2^{-N} ·) φ → φ`  in `𝓢(V, ℂ)` as `N → ∞`   (`tendsto_smulLeft_lowSchwartz`).

This is what makes the Littlewood–Paley reconstruction `S_N u → u` hold for every tempered
distribution `u`.

## Proof

Write `χ(2^{-N} x) − 1 = −η(c x)` with `η = 1 − χ` and `c = 2^{-N} ≤ 1`. The function `η`
vanishes on the unit ball and has bounded derivatives `‖D^i η‖ ≤ B_i`. Hence
`‖D^i [η(c ·)](x)‖ ≤ c B_i (1 + ‖x‖)` for every `i`. For `i ≥ 1` this is the chain-rule factor
`c^i ≤ c`. For `i = 0` it is the support condition: `η(cx) ≠ 0` forces `1 < c‖x‖`. Leibniz'
rule then bounds every Schwartz seminorm of `η(c ·) φ` by `c` times a constant.
-/

open Filter Topology SchwartzMap
open scoped ContDiff

noncomputable section

namespace Besov

namespace Cutoff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (χ : Cutoff V)

/-- The complementary cutoff `η = 1 − χ` (complex valued). -/
def co (y : V) : ℂ := 1 - (χ y : ℂ)

omit [FiniteDimensional ℝ V] in
/-- If `‖y‖ ≤ 1`, then `χ.co y` vanishes. -/
theorem co_eq_zero {y : V} (hy : ‖y‖ ≤ 1) : χ.co y = 0 := by
  simp [co, χ.eq_one y hy]

/-- `χ.co` equals `(fun _ => (1 : ℂ)) - ⇑(χ.lowSchwartz 0)`. -/
theorem co_eq_const_sub : χ.co = (fun _ => (1 : ℂ)) - ⇑(χ.lowSchwartz 0) := by
  funext y
  simp [co, low]

/-- `χ.co` is smooth. -/
theorem contDiff_co : ContDiff ℝ ∞ χ.co := by
  rw [co_eq_const_sub]
  exact contDiff_const.sub ((χ.lowSchwartz 0).smooth ⊤)

/-- Uniform bounds for the derivatives of `η = 1 − χ`. -/
theorem norm_iteratedFDeriv_co_le (i : ℕ) (y : V) :
    ‖iteratedFDeriv ℝ i χ.co y‖ ≤ 1 + SchwartzMap.seminorm ℝ 0 i (χ.lowSchwartz 0) := by
  rw [co_eq_const_sub, iteratedFDeriv_sub_apply contDiff_const.contDiffAt
    (((χ.lowSchwartz 0).smooth ⊤).contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_iteratedFDeriv_le_seminorm ℝ _ _ _))
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · simp [iteratedFDeriv_const_of_ne hi.ne']

/-- `‖D^i [η(c ·)](x)‖ ≤ c B_i (1 + ‖x‖)` for `0 < c ≤ 1`. -/
theorem norm_iteratedFDeriv_co_comp_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (i : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ i (fun y => χ.co (c • y)) x‖ ≤
      c * (1 + SchwartzMap.seminorm ℝ 0 i (χ.lowSchwartz 0)) * (1 + ‖x‖) := by
  set B := 1 + SchwartzMap.seminorm ℝ 0 i (χ.lowSchwartz 0) with hB
  have hB0 : 0 ≤ B := by positivity
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [norm_iteratedFDeriv_zero]
    by_cases hx : c * ‖x‖ ≤ 1
    · rw [χ.co_eq_zero (by rwa [norm_smul, Real.norm_of_nonneg hc0.le]), norm_zero]
      positivity
    · push Not at hx
      have h0 := χ.norm_iteratedFDeriv_co_le 0 (c • x)
      rw [norm_iteratedFDeriv_zero] at h0
      calc ‖χ.co (c • x)‖ ≤ B := h0
        _ ≤ B * (c * ‖x‖) := le_mul_of_one_le_right hB0 hx.le
        _ ≤ c * B * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
  · set L : V →L[ℝ] V := c • ContinuousLinearMap.id ℝ V with hL
    have hLn : ‖L‖ ≤ c := by
      rw [hL, norm_smul, Real.norm_of_nonneg hc0.le]
      exact mul_le_of_le_one_right hc0.le ContinuousLinearMap.norm_id_le
    have hcomp : (fun y => χ.co (c • y)) = χ.co ∘ L := rfl
    rw [hcomp, L.iteratedFDeriv_comp_right χ.contDiff_co x (by exact_mod_cast le_top)]
    calc ‖(iteratedFDeriv ℝ i χ.co (L x)).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDeriv ℝ i χ.co (L x)‖ * ∏ _ : Fin i, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ B * c ^ i := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul (χ.norm_iteratedFDeriv_co_le i _)
            (pow_le_pow_left₀ (norm_nonneg _) hLn i) (by positivity) hB0
      _ ≤ B * c := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          calc c ^ i ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 hi
            _ = c := pow_one c
      _ ≤ c * B * (1 + ‖x‖) := by nlinarith [norm_nonneg x, mul_nonneg hc0.le hB0]

/-- Every Schwartz seminorm of `η(c ·) φ` is `O(c)`. -/
theorem seminorm_co_smul_le (φ : 𝓢(V, ℂ)) (k n : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (x : V) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => χ.co (c • y) • φ y) x‖ ≤
      c * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (1 + SchwartzMap.seminorm ℝ 0 i (χ.lowSchwartz 0)) *
        (SchwartzMap.seminorm ℝ k (n - i) φ + SchwartzMap.seminorm ℝ (k + 1) (n - i) φ) := by
  have hg : ContDiff ℝ ∞ fun y => χ.co (c • y) :=
    χ.contDiff_co.comp (contDiff_const_smul c)
  have hL := norm_iteratedFDeriv_smul_le hg (φ.smooth ⊤) x (n := n) (by exact_mod_cast le_top)
  rw [Finset.mul_sum]
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => χ.co (c • y) • φ y) x‖
      ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y => χ.co (c • y)) x‖ * ‖iteratedFDeriv ℝ (n - i) φ x‖ :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y => χ.co (c • y)) x‖ *
            (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) φ x‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        set B := 1 + SchwartzMap.seminorm ℝ 0 i (χ.lowSchwartz 0)
        have h1 := χ.norm_iteratedFDeriv_co_comp_le hc0 hc1 i x
        have h2 := SchwartzMap.le_seminorm ℝ k (n - i) φ x
        have h3 := SchwartzMap.le_seminorm ℝ (k + 1) (n - i) φ x
        have hD : 0 ≤ ‖iteratedFDeriv ℝ (n - i) φ x‖ := norm_nonneg _
        have hxk : 0 ≤ ‖x‖ ^ k := by positivity
        have hch : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
        calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => χ.co (c • y)) x‖ *
              (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) φ x‖)
            ≤ (n.choose i : ℝ) * (c * B * (1 + ‖x‖)) *
              (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) φ x‖) := by gcongr
          _ = c * ((n.choose i : ℝ) * B * (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) φ x‖ +
              ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) φ x‖)) := by ring
          _ ≤ c * ((n.choose i : ℝ) * B * (SchwartzMap.seminorm ℝ k (n - i) φ +
              SchwartzMap.seminorm ℝ (k + 1) (n - i) φ)) := by gcongr

/-- **Cutoff approximation in `𝓢`**: `χ(2^{-N} ·) φ → φ` in the Schwartz topology. -/
theorem tendsto_smulLeft_lowSchwartz (φ : 𝓢(V, ℂ)) :
    Tendsto (fun N => SchwartzMap.smulLeftCLM ℂ (χ.lowSchwartz N : V → ℂ) φ) atTop (𝓝 φ) := by
  rw [(schwartz_withSeminorms ℂ V ℂ).tendsto_nhds _ φ]
  rintro ⟨k, n⟩ ε hε
  set M := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (1 + SchwartzMap.seminorm ℝ 0 i (χ.lowSchwartz 0)) *
    (SchwartzMap.seminorm ℝ k (n - i) φ + SchwartzMap.seminorm ℝ (k + 1) (n - i) φ) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => by positivity
  -- `2^{-N} M → 0`
  have hlim : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹ * M) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => ((1 : ℝ) / 2) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [one_div, inv_pow] using this.mul_const M
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN
  set c : ℝ := ((2 : ℝ) ^ N)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hfun : ⇑(SchwartzMap.smulLeftCLM ℂ (χ.lowSchwartz N : V → ℂ) φ - φ) =
      -fun y => χ.co (c • y) • φ y := by
    funext y
    rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply
      (χ.lowSchwartz N).hasTemperateGrowth]
    simp only [lowSchwartz_apply, low, co, Pi.neg_apply, smul_eq_mul, hc]
    ring
  refine lt_of_le_of_lt ?_ hN
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  rw [hfun, iteratedFDeriv_neg_apply, norm_neg]
  exact χ.seminorm_co_smul_le φ k n hc0 hc1 x

end Cutoff

end Besov

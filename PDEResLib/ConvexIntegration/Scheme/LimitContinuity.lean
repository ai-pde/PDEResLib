import PDEResLib.ConvexIntegration.Scheme.LimitFunctions

/-!
# Continuity in time of the limit functions, and the estimate (30)

For the concrete limits `ρ`, `u` of the `L^p` scheme (`Scheme/LimitFunctions.lean`) this file
proves

* `LpIterationData.continuousLp_ρ`, `LpIterationData.continuousLp_u`: `ρ ∈ C([0,1]; L^p)` and
  `u ∈ C([0,1]; L^{p'})`, provided the initial defect `R₀` vanishes near `t = 0` and `t = 1`
  (part (a) of Theorem 1.2 of Modena–Székelyhidi for the first two norms);
* `LpIterationData.eLpNorm_ρ_sub_ρ₀_le`: the estimate (30), `‖ρ(t) − ρ₀(t)‖_{L^p} ≤ M η C₀` with
  `C₀` depending only on a bound for `‖R₀(t)‖_{L¹}`.

The common mechanism is `continuousLp_of_limit`: a map `g` into `L^q`, continuous on `(0,1)`, whose
distance to the smooth periodic initial datum `F` is `≤ C min(t, 1-t)^c` near the endpoints, defines
(together with `F` outside `(0,1)`) a function continuous in `L^q` on all of `[0,1]`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal

namespace ConvexIntegration

section generic

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

omit [NormedSpace ℝ E] [Fact (1 ≤ q)] in
/-- `‖⇑g - ⇑g'‖_{L^q} = edist g g'` for `g g' ∈ L^q`. -/
theorem eLpNorm_coe_sub_coe (g g' : Lp E q (vol ι)) :
    eLpNorm (fun x => g x - g' x) q (vol ι) = edist g g' := by
  rw [Lp.edist_def]
  rfl

omit [Fact (1 ≤ q)] in
/-- The endpoint majorant tends to `0`. -/
theorem tendsto_majorant_zero {F : ℝ → (ι → ℝ) → E} (hF : IsSmoothPeriodic F) {C c : ℝ}
    (hc : 0 < c) {t₀ : ℝ} (ht₀ : min t₀ (1 - t₀) = 0) :
    Tendsto (fun t => ENNReal.ofReal (C * min t (1 - t) ^ c)
      + eLpNorm (fun x => F t x - F t₀ x) q (vol ι)) (𝓝 t₀) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => C * min t (1 - t) ^ c) (𝓝 t₀) (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have hmin : Tendsto (fun t : ℝ => min t (1 - t)) (𝓝 t₀) (𝓝 (min t₀ (1 - t₀))) :=
      tendsto_id.min (tendsto_const_nhds.sub tendsto_id)
    rw [ht₀] at hmin
    have := hmin.rpow_const (Or.inr hc.le)
    rwa [Real.zero_rpow hc.ne'] at this
  rw [mul_zero] at h1
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  have := h2.add (hF.tendsto_eLpNorm_sub t₀ q)
  rwa [add_zero] at this

/-- Generic: `g` continuous on `(0,1)` into `L^q`, `f = ⇑(g t)` on `(0,1)`, `f = F` (smooth
periodic) off `(0,1)`, and `‖g t − toLp (F t)‖ ≤ C · min t (1 − t) ^ c` for
`t ∈ (0, ε) ∪ (1 − ε, 1)` with `c > 0` ⇒ `ContinuousLp f q (Icc 0 1)`. -/
theorem continuousLp_of_limit {F : ℝ → (ι → ℝ) → E} (hF : IsSmoothPeriodic F)
    {g : ℝ → Lp E q (vol ι)} (hg : ContinuousOn g (Ioo 0 1)) {f : ℝ → (ι → ℝ) → E}
    (hf₁ : ∀ t ∈ Ioo (0 : ℝ) 1, f t = ⇑(g t)) (hf₂ : ∀ t, t ∉ Ioo (0 : ℝ) 1 → f t = F t)
    {ε C c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, t < ε ∨ 1 - ε < t →
      ‖g t - hF.toLp q t‖ ≤ C * min t (1 - t) ^ c) :
    ContinuousLp f q (Icc 0 1) := by
  have hq : (1 : ℝ≥0∞) ≤ q := Fact.out
  -- the endpoint estimate: for `t ∈ (0,1)` near an endpoint `t₀ ∈ {0, 1}`
  have hend : ∀ t₀ : ℝ, t₀ ∉ Ioo (0 : ℝ) 1 → ∀ t ∈ Ioo (0 : ℝ) 1, t < ε ∨ 1 - ε < t →
      eLpNorm (fun x => f t x - f t₀ x) q (vol ι)
        ≤ ENNReal.ofReal (C * min t (1 - t) ^ c)
          + eLpNorm (fun x => F t x - F t₀ x) q (vol ι) := by
    intro t₀ ht₀ t ht hside
    rw [hf₁ t ht, hf₂ t₀ ht₀]
    have hsplit : (fun x => g t x - F t₀ x)
        = fun x => (g t x - F t x) + (F t x - F t₀ x) := by
      funext x; exact (sub_add_sub_cancel _ _ _).symm
    rw [hsplit]
    refine (eLpNorm_add_le hq).trans ?_
    gcongr
    · show eLpNorm (fun x => g t x - F t x) q (vol ι) ≤ _
      rw [hF.eLpNorm_coe_sub q (g t) t, edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (hbound t ht hside)
  intro t₀ ht₀
  by_cases hmem : t₀ ∈ Ioo (0 : ℝ) 1
  · -- interior point
    have hcont : ContinuousAt g t₀ := hg.continuousAt (isOpen_Ioo.mem_nhds hmem)
    have h1 : Tendsto (fun t => edist (g t) (g t₀)) (𝓝 t₀) (𝓝 0) :=
      tendsto_iff_edist_tendsto_0.1 hcont
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hmem)] with t ht
    rw [hf₁ t ht, hf₁ t₀ hmem]
    have hm : AEStronglyMeasurable (fun x => g t x - g t₀ x) (vol ι) :=
      (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
    rw [PDEResLib.eLpNormWithoutMeasurability_eq hm, eLpNorm_coe_sub_coe]
  · -- endpoint: `t₀ = 0` or `t₀ = 1`
    have hcases : t₀ = 0 ∨ t₀ = 1 := by
      rcases ht₀ with ⟨h0, h1⟩
      rcases h0.lt_or_eq with h0 | h0
      · rcases h1.lt_or_eq with h1 | h1
        · exact absurd ⟨h0, h1⟩ hmem
        · exact Or.inr h1
      · exact Or.inl h0.symm
    have hmin : min t₀ (1 - t₀) = 0 := by rcases hcases with rfl | rfl <;> simp
    have hside : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀, t < ε ∨ 1 - ε < t := by
      rcases hcases with rfl | rfl
      · exact ((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds).mono fun t ht => Or.inl ht
      · exact ((eventually_gt_nhds (by linarith : (1 : ℝ) - ε < 1)).filter_mono
          nhdsWithin_le_nhds).mono fun t ht => Or.inr ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_majorant_zero (q := q) hF (C := C) hc hmin).mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall fun _ => by simp) ?_
    filter_upwards [hside, self_mem_nhdsWithin] with t ht htI
    by_cases htm : t ∈ Ioo (0 : ℝ) 1
    · exact PDEResLib.eLpNormWithoutMeasurability_le.trans (hend t₀ hmem t htm ht)
    · -- `t` is itself an endpoint: both values are those of `F`
      rw [hf₂ t htm, hf₂ t₀ hmem]
      exact PDEResLib.eLpNormWithoutMeasurability_le.trans le_add_self

end generic

namespace LpIterationData

variable {n : ℕ} {p p' pt : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ pt)]
  (D : LpIterationData n p p' pt)

omit [Fact (1 ≤ p')] [Fact (1 ≤ pt)] in
include D in
/-- `p.toReal` is positive. -/
theorem toReal_pos_p : 0 < p.toReal :=
  ENNReal.toReal_pos (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' D.hp

omit [Fact (1 ≤ p)] [Fact (1 ≤ pt)] in
include D in
/-- `p'.toReal` is positive. -/
theorem toReal_pos_p' : 0 < p'.toReal :=
  ENNReal.toReal_pos (one_pos.trans_le (Fact.out : 1 ≤ p')).ne' D.hp'

/-- If `0 < c`, then `(1 - ratio c)⁻¹` is nonnegative. -/
theorem one_sub_ratio_inv_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ (1 - ratio c)⁻¹ :=
  inv_nonneg.2 (sub_nonneg.2 (ratio_lt_one hc).le)

/-- **(a)**: `ρ ∈ C([0,1]; L^p)`, provided the initial defect vanishes near the endpoints. -/
theorem continuousLp_ρ {ε : ℝ} (hε : 0 < ε) (hR : ∀ t, t < ε ∨ 1 - ε < t → D.s₀.R t = 0) :
    ContinuousLp D.ρ p (Icc 0 1) := by
  have hc := inv_pos.2 D.toReal_pos_p
  refine continuousLp_of_limit D.s₀.ρ_smooth D.continuousOn_limρ (fun t ht => D.ρ_eq_of_mem ht)
    (fun t ht => D.ρ_eq_of_notMem ht) hε (C := D.M * D.η * (1 + (1 - ratio p.toReal⁻¹)⁻¹)) hc
    fun t ht h => D.norm_limρ_sub_le_of_R_eq_zero ht (hR t h)

/-- **(a)**: `u ∈ C([0,1]; L^{p'})`, provided the initial defect vanishes near the endpoints. -/
theorem continuousLp_u {ε : ℝ} (hε : 0 < ε) (hR : ∀ t, t < ε ∨ 1 - ε < t → D.s₀.R t = 0) :
    ContinuousLp D.u p' (Icc 0 1) := by
  have hc := inv_pos.2 D.toReal_pos_p'
  refine continuousLp_of_limit D.s₀.u_smooth D.continuousOn_limu (fun t ht => D.u_eq_of_mem ht)
    (fun t ht => D.u_eq_of_notMem ht) hε (C := D.M * D.η⁻¹ * (1 + (1 - ratio p'.toReal⁻¹)⁻¹))
    hc fun t ht h => D.norm_limu_sub_le_of_R_eq_zero ht (hR t h)

/-- **(30)** with a uniform bound `Dbd` on `‖R₀(t)‖_{L¹}`; for `t ∉ (0,1)` the left side is `0`. -/
theorem eLpNorm_ρ_sub_ρ₀_le {Dbd : ℝ}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (D.s₀.R t) 1 (vol (Fin (n + 1)))).toReal ≤ Dbd)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eLpNorm (fun x => D.ρ t x - D.s₀.ρ t x) p (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (D.M * D.η * ((1 - ratio p.toReal⁻¹)⁻¹ + 2 * (Dbd + 1) ^ p.toReal⁻¹)) := by
  by_cases hmem : t ∈ Ioo (0 : ℝ) 1
  · rw [D.eLpNorm_ρ_sub_ρ₀ hmem]
    refine ENNReal.ofReal_le_ofReal ((D.norm_limρ_sub_le hmem).trans ?_)
    have hc := inv_pos.2 D.toReal_pos_p
    have hM := D.M_pos
    have hη := D.η_pos
    have hpow : ((eLpNorm (D.s₀.R t) 1 (vol (Fin (n + 1)))).toReal + 1) ^ p.toReal⁻¹
        ≤ (Dbd + 1) ^ p.toReal⁻¹ :=
      Real.rpow_le_rpow (by positivity) (by linarith [hD t ht]) hc.le
    gcongr
  · rw [D.ρ_eq_of_notMem hmem]
    simp only [sub_self, eLpNorm_zero']
    exact bot_le

end LpIterationData

end ConvexIntegration

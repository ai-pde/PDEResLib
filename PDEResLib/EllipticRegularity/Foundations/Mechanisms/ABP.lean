import PDEResLib.Toolkit.Calculus.Convex.ConvexEnvelope
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The abstract Alexandrov–Bakelman–Pucci engine

Let `g` be continuous on `B̄_1`, `g ≥ 0` on `B_3 ∖ B_1`, and `Γ = convexEnvelope B_3 g`. The
**contact set** is `{y ∈ B_1 | Γ y = g y < 0}`. The engine turns a *pinching* property of `Γ` at
contact points into a bound for `sup (−g)⁺`:

* `abp_cover` — if balls `B_{r_i}(x_i)` cover the contact set and `Γ` is pinched within
  `A_i r_i²` of a supporting affine function on `B_{2r_i}(x_i)`, then
  `sup (−g)⁺ ≤ C (∑ᵢ (A_i r_i)^d)^{1/d}` (stated for the `d`-th power);
* `abp_integral` — if at every contact point `Γ` is pinched at all small scales `r` with opening
  `A ≥ a` on `B_{4r}(x₀)`, for a continuous `a`, then `sup (−g)⁺ ≤ C ‖a⁺‖_{L^d(contact set)}`.

The pinching itself is the PDE input: `Elliptic/Viscosity/ABP.lean` proves it for
second-order viscosity supersolutions (`a = C f⁺`); the nonlocal theory (Caffarelli–Silvestre)
proves a covering by pinched balls and uses `abp_cover`. `C = C(d)`.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 3.
-/

open MeasureTheory Metric Filter Geometry
open scoped RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The contact set of the ABP construction. -/
def abpContact (g : E → ℝ) : Set E :=
  {y | y ∈ ball (0 : E) 1 ∧ convexEnvelope (ball 0 3) g y = g y ∧ g y < 0}


/-! ### Geometry of the envelope -/

/-- `g` is bounded below on `B₃` when it is continuous on `B̄₁` and nonnegative on `B₃ ∖ B₁`. -/
theorem bddBelow_image_ball_three {g : E → ℝ} (hg : ContinuousOn g (closedBall 0 1))
    (hg0 : ∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y) : BddBelow (g '' ball 0 3) := by
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : E) 1).bddBelow_image hg
  refine ⟨min m 0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  by_cases h : y ∈ ball (0 : E) 1
  · exact (min_le_left _ _).trans (hm ⟨y, ball_subset_closedBall h, rfl⟩)
  · exact (min_le_right _ _).trans (hg0 y hy h)

/-- A point of `B̄₁` where `g < 0` lies in `B₁` (as `g ≥ 0` on the unit sphere). -/
theorem mem_ball_one_of_neg {g : E → ℝ} (hg0 : ∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y)
    {x : E} (hx : x ∈ closedBall (0 : E) 1) (hgx : g x < 0) : x ∈ ball (0 : E) 1 := by
  by_contra h
  exact (hg0 x (closedBall_subset_ball (by norm_num) hx) h).not_gt hgx

/-- The convex envelope `Γ` is continuous on `B̄₁` (a convex function on the open set `B₃`). -/
theorem continuousOn_convexEnvelope_closedBall {g : E → ℝ} (hg : ContinuousOn g (closedBall 0 1))
    (hg0 : ∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y) :
    ContinuousOn (convexEnvelope (ball 0 3) g) (closedBall 0 1) :=
  ((convexOn_convexEnvelope (convex_ball 0 3) (bddBelow_image_ball_three hg hg0)).continuousOn
    isOpen_ball).mono (closedBall_subset_ball (by norm_num))

/-- Slope sets are monotone in the set of touching points. -/
theorem subdiff_mono {s A B : Set E} {Γ : E → ℝ} (h : A ⊆ B) : subdiff s Γ A ⊆ subdiff s Γ B := by
  rintro ξ ⟨x, hx, hξ⟩
  exact ⟨x, h hx, hξ⟩

/-- **Slopes reach deep contact points.** If `g x₀ < 0` at `x₀ ∈ B₁`, every slope
`|ξ| ≤ −g x₀ / 7` supports `Γ` at a contact point where moreover `g ≤ g x₀ / 2`. -/
theorem closedBall_subset_subdiff_abpContact {g : E → ℝ} (hg : ContinuousOn g (closedBall 0 1))
    (hg0 : ∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y) {x₀ : E}
    (hx₀ : x₀ ∈ ball (0 : E) 1) (hgx₀ : g x₀ < 0) :
    closedBall (0 : E) (-g x₀ / 7) ⊆ subdiff (ball 0 3) (convexEnvelope (ball 0 3) g)
      {x | x ∈ abpContact g ∧ g x ≤ g x₀ / 2} := by
  intro ξ hξ
  have h13 : closedBall (0 : E) 1 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have hD : ∀ x ∈ ball (0 : E) 3, ∀ y ∈ ball (0 : E) 3, dist x y ≤ 6 := fun x hx y hy ↦ by
    rw [mem_ball_zero_iff] at hx hy
    linarith [dist_le_norm_add_norm x y]
  have hξ' : ξ ∈ ball (0 : E) (-g x₀ / 6) := closedBall_subset_ball (by linarith) hξ
  obtain ⟨x, ⟨hxK, hΓx, hgx⟩, hsupp⟩ := ball_subset_subdiff_contact (isCompact_closedBall 0 1) h13
    hD hg (fun y hy ↦ hg0 y hy.1 fun h ↦ hy.2 (ball_subset_closedBall h))
    (ball_subset_closedBall hx₀) (neg_neg _).symm hξ'
  refine ⟨x, ⟨⟨mem_ball_one_of_neg hg0 hxK hgx, hΓx, hgx⟩, ?_⟩, hsupp⟩
  have hx₀3 := h13 (ball_subset_closedBall hx₀)
  have h1 := hsupp x₀ hx₀3
  have h2 := convexEnvelope_le (bddBelow_image_ball_three hg hg0) hx₀3
  have h3 : -⟪ξ, x₀ - x⟫ ≤ ‖ξ‖ * ‖x₀ - x‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have h4 : ‖ξ‖ ≤ -g x₀ / 7 := mem_closedBall_zero_iff.1 hξ
  have h5 : ‖x₀ - x‖ ≤ 2 := by
    rw [mem_ball_zero_iff] at hx₀
    rw [mem_closedBall_zero_iff] at hxK
    linarith [norm_sub_le x₀ x]
  have h6 : ‖ξ‖ * ‖x₀ - x‖ ≤ -g x₀ / 7 * 2 := mul_le_mul h4 h5 (norm_nonneg _) (by linarith)
  linarith

/-- The deep part `{x ∈ contact set | g x ≤ m}` (`m < 0`) of the contact set is closed. -/
theorem isClosed_abpContact_le {g : E → ℝ} (hg : ContinuousOn g (closedBall 0 1))
    (hg0 : ∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y) {m : ℝ} (hm : m < 0) :
    IsClosed {x | x ∈ abpContact g ∧ g x ≤ m} := by
  have hc : ContinuousOn (fun x ↦ (convexEnvelope (ball 0 3) g x - g x, g x))
      (closedBall (0 : E) 1) :=
    ((continuousOn_convexEnvelope_closedBall hg hg0).sub hg).prodMk hg
  convert hc.preimage_isClosed_of_isClosed isClosed_closedBall
    ((isClosed_singleton (x := (0 : ℝ))).prod (isClosed_Iic (a := m))) using 1
  ext x
  simp only [abpContact, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_Iic, sub_eq_zero]
  constructor
  · rintro ⟨⟨hx, hΓ, -⟩, hle⟩
    exact ⟨ball_subset_closedBall hx, hΓ, hle⟩
  · rintro ⟨hx, hΓ, hle⟩
    exact ⟨⟨mem_ball_one_of_neg hg0 hx (hle.trans_lt hm), hΓ, hle.trans_lt hm⟩, hle⟩

/-! ### The covering bound -/

/-- **Covering bound.** If `B̄_ρ ⊆ ∂Γ(S)` and `S` is covered by countably many balls
`B_{r_i}(x_i)` on whose doubles `Γ` lies within `A_i r_i²` of a supporting plane, then
`ρ^d ≤ ∑ᵢ (A_i r_i)^d`. -/
theorem ofReal_pow_le_tsum_of_cover {s S : Set E} {Γ : E → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hS : closedBall (0 : E) ρ ⊆ subdiff s Γ S) {ι : Type*} [Countable ι] (x ξ : ι → E)
    (r A : ι → ℝ) (hr : ∀ i, 0 < r i) (hs : ∀ i, ball (x i) (2 * r i) ⊆ s)
    (hsupp : ∀ i, ∀ y ∈ s, Γ (x i) + ⟪ξ i, y - x i⟫ ≤ Γ y)
    (hpinch : ∀ i, ∀ y ∈ ball (x i) (2 * r i), Γ y ≤ Γ (x i) + ⟪ξ i, y - x i⟫ + A i * r i ^ 2)
    (hcov : S ⊆ ⋃ i, ball (x i) (r i)) :
    ENNReal.ofReal ρ ^ d ≤ ∑' i, ENNReal.ofReal (A i * r i) ^ d := by
  set ω := volume (closedBall (0 : E) 1)
  have hsub : subdiff s Γ S ⊆ ⋃ i, subdiff s Γ (ball (x i) (r i)) := by
    rintro η ⟨y, hy, hη⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hy)
    exact Set.mem_iUnion.2 ⟨i, y, hi, hη⟩
  have hterm (i) : volume (subdiff s Γ (ball (x i) (r i))) ≤
      ENNReal.ofReal (A i * r i) ^ d * ω := by
    have hA : 0 ≤ A i * r i := by
      have h := hpinch i (x i) (mem_ball_self (by linarith [hr i]))
      rw [sub_self, inner_zero_right, add_zero, le_add_iff_nonneg_right, sq, ← mul_assoc] at h
      exact nonneg_of_mul_nonneg_left h (hr i)
    have h := volume_subdiff_ball_le (hr i) (hs i) (hsupp i) (hpinch i)
    rwa [show A i * r i ^ 2 / r i = A i * r i by field_simp [(hr i).ne'],
      ENNReal.ofReal_pow hA] at h
  refine (ENNReal.mul_le_mul_iff_left (measure_closedBall_pos volume (0 : E) one_pos).ne'
    measure_closedBall_lt_top.ne).1 ?_
  calc ENNReal.ofReal ρ ^ d * ω = volume (closedBall (0 : E) ρ) := by
        rw [Measure.addHaar_closedBall' volume 0 hρ, finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow hρ]
    _ ≤ ∑' i, volume (subdiff s Γ (ball (x i) (r i))) :=
        (measure_mono (hS.trans hsub)).trans (measure_iUnion_le _)
    _ ≤ ∑' i, ENNReal.ofReal (A i * r i) ^ d * ω := tsum_le_tsum hterm
    _ = (∑' i, ENNReal.ofReal (A i * r i) ^ d) * ω := ENNReal.tsum_mul_right

variable (d) in
/-- **ABP, covering form.** -/
theorem abp_cover (hd : d ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : E → ℝ), ContinuousOn g (closedBall 0 1) →
      (∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y) →
      ∀ {ι : Type} [Countable ι] (x ξ : ι → E) (r A : ι → ℝ),
      (∀ i, x i ∈ ball (0 : E) 1) → (∀ i, 0 < r i) → (∀ i, r i ≤ 1) →
      (∀ i, ∀ y ∈ ball (0 : E) 3,
        convexEnvelope (ball 0 3) g (x i) + ⟪ξ i, y - x i⟫ ≤ convexEnvelope (ball 0 3) g y) →
      (∀ i, ∀ y ∈ ball (x i) (2 * r i), convexEnvelope (ball 0 3) g y ≤
        convexEnvelope (ball 0 3) g (x i) + ⟪ξ i, y - x i⟫ + A i * r i ^ 2) →
      abpContact g ⊆ ⋃ i, ball (x i) (r i) →
      ∀ x₀ ∈ ball (0 : E) 1,
        ENNReal.ofReal (max (-g x₀) 0) ^ d ≤ ENNReal.ofReal C * ∑' i,
        ENNReal.ofReal (A i * r i) ^ d := by
  refine ⟨7 ^ d, by positivity, ?_⟩
  intro g hg hg0 ι _ x ξ r A hx hr hr1 hsupp hpinch hcov x₀ hx₀
  rcases le_or_gt 0 (g x₀) with h | h
  · rw [max_eq_right (by linarith), ENNReal.ofReal_zero, zero_pow hd]
    exact bot_le
  have hs : ∀ i, ball (x i) (2 * r i) ⊆ ball 0 3 := fun i ↦ ball_subset_ball' <| by
    have := mem_ball_zero_iff.1 (hx i)
    rw [dist_zero_right]
    linarith [hr1 i]
  have key := ofReal_pow_le_tsum_of_cover (by linarith : 0 ≤ -g x₀ / 7)
    ((closedBall_subset_subdiff_abpContact hg hg0 hx₀ h).trans (subdiff_mono fun y hy ↦ hy.1))
    x ξ r A hr hs hsupp hpinch hcov
  rw [max_eq_left (by linarith)]
  calc ENNReal.ofReal (-g x₀) ^ d = ENNReal.ofReal (7 ^ d) * ENNReal.ofReal (-g x₀ / 7) ^ d := by
        rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf
    _ ≤ _ := by gcongr

/-! ### The integral form: limits and the Vitali covering -/

section Limits

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- **Shrinking neighbourhoods.** If `K ≤ c ∫_{N_δ(F)} ψ` for every `δ > 0`, with `F` closed and
`ψ` integrable, then `K ≤ c ∫_F ψ`. -/
theorem le_setLIntegral_of_cthickening {K c : ℝ≥0∞} (hc : c ≠ ∞) {F : Set X} (hF : IsClosed F)
    {ψ : X → ℝ≥0∞} (hψ : ∫⁻ y, ψ y ∂μ ≠ ∞)
    (h : ∀ δ > 0, K ≤ c * ∫⁻ y in cthickening δ F, ψ y ∂μ) : K ≤ c * ∫⁻ y in F, ψ y ∂μ := by
  have hν : ∀ S, MeasurableSet S → μ.withDensity ψ S = ∫⁻ y in S, ψ y ∂μ :=
    fun S hS ↦ withDensity_apply _ hS
  have ht := tendsto_measure_cthickening_of_isClosed (μ := μ.withDensity ψ)
    ⟨1, one_pos, by
      rw [hν _ isClosed_cthickening.measurableSet]
      exact ne_top_of_le_ne_top hψ (setLIntegral_le_lintegral _ _)⟩ hF
  rw [hν F hF.measurableSet] at ht
  refine ge_of_tendsto (ENNReal.Tendsto.const_mul (ht.mono_left nhdsWithin_le_nhds) (Or.inr hc))
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun δ hδ ↦ ?_)
  rw [hν _ isClosed_cthickening.measurableSet]
  exact h δ hδ

/-- **Removing the `+ ε`.** For `f` continuous and bounded above on a measurable `F` of finite
measure, if `K ≤ c ∫_F (f + ε)^d` for every `ε > 0` then `K ≤ c ∫_F f^d`. -/
theorem le_setLIntegral_of_add {K c : ℝ≥0∞} (hc : c ≠ ∞) {F : Set X} (hF : MeasurableSet F)
    (hFfin : μ F ≠ ∞) {f : X → ℝ} (hf : ContinuousOn f F) {B : ℝ} (hB : ∀ y ∈ F, f y ≤ B)
    (h : ∀ ε > 0, K ≤ c * ∫⁻ y in F, ENNReal.ofReal (f y + ε) ^ d ∂μ) :
    K ≤ c * ∫⁻ y in F, ENNReal.ofReal (f y) ^ d ∂μ := by
  have hpw : Continuous fun t : ℝ ↦ ENNReal.ofReal t ^ d :=
    (ENNReal.continuous_pow d).comp ENNReal.continuous_ofReal
  have hlim : Tendsto (fun ε : ℝ ↦ ∫⁻ y in F, ENNReal.ofReal (f y + ε) ^ d ∂μ) (𝓝[>] 0)
      (𝓝 (∫⁻ y in F, ENNReal.ofReal (f y) ^ d ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun _ ↦ ENNReal.ofReal (B + 1) ^ d) (.of_forall fun ε ↦
        (hpw.comp_continuousOn (hf.add continuousOn_const)).aemeasurable hF) ?_ ?_
      (.of_forall fun y ↦ ((hpw.comp (continuous_const.add continuous_id)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
      gcongr
      exacts [hB y hy, hε.2.le]
    · rw [setLIntegral_const]
      finiteness
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul hlim (Or.inr hc))
    (eventually_nhdsWithin_of_forall h)

/-- **Shrinking neighbourhoods and an added constant.** Let `F ⊆ W` be compact and `f` continuous
on `W`. If `K ≤ c ∫ (f + ε)₊ᵈ` over `W` intersected with the closed `δ`-neighbourhood of `F`, for
all `ε, δ > 0`, then `K ≤ c ∫_F f₊ᵈ`. -/
theorem le_setLIntegral_of_cthickening_add [IsFiniteMeasureOnCompacts μ] {K c : ℝ≥0∞} (hc : c ≠ ∞)
    {F W : Set X} (hF : IsCompact F) (hW : IsCompact W) (hFW : F ⊆ W) {f : X → ℝ}
    (hf : ContinuousOn f W)
    (h : ∀ ε > 0, ∀ δ > 0,
      K ≤ c * ∫⁻ y in W ∩ cthickening δ F, ENNReal.ofReal (f y + ε) ^ d ∂μ) :
    K ≤ c * ∫⁻ y in F, ENNReal.ofReal (f y) ^ d ∂μ := by
  obtain ⟨B, hB⟩ := hW.bddAbove_image hf
  refine le_setLIntegral_of_add hc hF.measurableSet hF.measure_lt_top.ne (hf.mono hFW)
    (fun y hy ↦ hB ⟨y, hFW hy, rfl⟩) fun ε hε ↦ ?_
  have hfin : ∫⁻ y, W.indicator (fun y ↦ ENNReal.ofReal (f y + ε) ^ d) y ∂μ ≠ ∞ := by
    rw [lintegral_indicator hW.measurableSet]
    refine (setLIntegral_lt_top_of_le_nnreal hW.measure_lt_top.ne
      ⟨(B + ε).toNNReal ^ d, fun y hy ↦ ?_⟩).ne
    rw [ENNReal.coe_pow]
    exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (by linarith [hB ⟨y, hy, rfl⟩])) d
  have := le_setLIntegral_of_cthickening hc hF.isClosed hfin fun δ hδ ↦ by
    rw [setLIntegral_indicator hW.measurableSet]
    exact h ε hε δ hδ
  rwa [setLIntegral_indicator hW.measurableSet, Set.inter_eq_right.2 hFW] at this

end Limits

/-- `‖f⁺‖_{Lⁿ}ⁿ = ∫ (f⁺)ⁿ` for a natural number `n ≠ 0`. -/
theorem eLpNorm_max_zero_pow_eq_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (hn : n ≠ 0) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun y ↦ max (f y) 0) n μ ^ n = ∫⁻ y, ENNReal.ofReal (max (f y) 0) ^ n ∂μ := by
  simpa [Real.eNorm_of_nonneg (le_max_right _ (0 : ℝ))] using
    PDEResLib.eLpNorm_rpow_toReal_eq_lintegral (p := n) (by exact_mod_cast hn) (by simp)
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hf :
        AEStronglyMeasurable (fun y ↦ max (f y) 0) _)

/-- **One term of the covering sum.** If `(A⁺)^d ≤ ψ` on `B_{r/6}(x)`, then
`((A r)⁺)^d |B₁| ≤ 6^d ∫_{B_{r/6}(x)} ψ`. -/
private theorem ofReal_mul_pow_mul_volume_le {x : E} {r A : ℝ} (hr : 0 < r) {ψ : E → ℝ≥0∞}
    (hψ : ∀ y ∈ ball x (r / 6), ENNReal.ofReal A ^ d ≤ ψ y) :
    ENNReal.ofReal (A * r) ^ d * volume (ball (0 : E) 1) ≤
      ENNReal.ofReal 6 ^ d * ∫⁻ y in ball x (r / 6), ψ y := by
  have h : ENNReal.ofReal (A * r) =
      ENNReal.ofReal 6 * (ENNReal.ofReal A * ENNReal.ofReal (r / 6)) := by
    rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  calc _ = ENNReal.ofReal 6 ^ d * (ENNReal.ofReal A ^ d * volume (ball x (r / 6))) := by
        rw [Measure.addHaar_ball_of_pos volume x (by positivity : 0 < r / 6),
          finrank_euclideanSpace_fin, ENNReal.ofReal_pow (by positivity), h]
        ring
    _ ≤ _ := by
        rw [← setLIntegral_const]
        gcongr ENNReal.ofReal 6 ^ d * ?_
        exact setLIntegral_mono_ae' measurableSet_ball (.of_forall hψ)

/-- **Choice of the radii.** Let `a` be continuous at `x`, and let `P r A` hold for all small
`r > 0` and all upper bounds `A` of `a` on `B_{4r}(x)`. Then there is an `r ≤ 6 δ` with
`P r (a(x) + ε/2)` such that `B_{4r}(x)` lies in a given neighborhood of `x` and
`|a - a(x)| < ε/2` on `B_{4r}(x)`. -/
private theorem exists_radius_of_eventually {a : E → ℝ} {x : E} {U : Set E} (hU : U ∈ 𝓝 x)
    (ha : ContinuousAt a x) {P : ℝ → ℝ → Prop}
    (hP : ∀ᶠ r in 𝓝[>] 0, ∀ A : ℝ, (∀ z ∈ ball x (4 * r), a z ≤ A) → P r A)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ r / 6 ≤ δ ∧ (∀ y ∈ ball x (4 * r), y ∈ U ∧ |a y - a x| < ε / 2) ∧
      P r (a x + ε / 2) := by
  obtain ⟨κ, hκ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((Filter.eventually_mem_set.2 hU).and (Metric.tendsto_nhds.1 ha (ε / 2) (half_pos hε)))
  obtain ⟨r, hr, hr0, hrκ⟩ := (hP.and (Ioo_mem_nhdsGT
    (lt_min (by positivity : 0 < 6 * δ) (by positivity : 0 < κ / 4)))).exists
  obtain ⟨hr1, hr2⟩ := lt_min_iff.1 hrκ
  have h (y) (hy : y ∈ ball x (4 * r)) : y ∈ U ∧ |a y - a x| < ε / 2 :=
    hball y (ball_subset_ball (by linarith) hy)
  exact ⟨r, hr0, by linarith, h, hr _ fun z hz ↦ by linarith [(abs_lt.1 (h z hz).2).2]⟩

/-- **Covering step of the integral form.** Under the pinching hypothesis, for all `ε, δ > 0`,
`(−g x₀/7)^d |B₁| ≤ 6^d ∫_{N_δ(F)} 1_{B̄₁} (a⁺ + ε)^d`, where `F = {x ∈ contact | g x ≤ g x₀/2}`.
The deep contact points carrying a slope are covered by Vitali balls `B_{6ρ}(x)`, with disjoint
cores `B_ρ(x)` and opening `A = a(x) + ε/2`. -/
theorem abp_integral_cover {g a : E → ℝ} (hg : ContinuousOn g (closedBall 0 1))
    (hg0 : ∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y)
    (ha : ContinuousOn a (closedBall 0 1))
    (hpinch : ∀ x ∈ abpContact g, ∀ ξ₀ : E,
      (∀ y ∈ ball (0 : E) 3,
        convexEnvelope (ball 0 3) g x + ⟪ξ₀, y - x⟫ ≤ convexEnvelope (ball 0 3) g y) →
      ∀ᶠ r in 𝓝[>] 0, ∀ A : ℝ, (∀ z ∈ ball x (4 * r), a z ≤ A) →
        ∀ y ∈ ball x (2 * r), convexEnvelope (ball 0 3) g y ≤
          convexEnvelope (ball 0 3) g x + ⟪ξ₀, y - x⟫ + A * r ^ 2)
    {x₀ : E} (hx₀ : x₀ ∈ ball (0 : E) 1) (hgx₀ : g x₀ < 0) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ENNReal.ofReal (-g x₀ / 7) ^ d * volume (ball (0 : E) 1) ≤ ENNReal.ofReal 6 ^ d *
      ∫⁻ y in cthickening δ {x | x ∈ abpContact g ∧ g x ≤ g x₀ / 2},
        (closedBall (0 : E) 1).indicator (fun y ↦ ENNReal.ofReal (max (a y) 0 + ε) ^ d) y := by
  set Γ := convexEnvelope (ball (0 : E) 3) g
  set F := {x | x ∈ abpContact g ∧ g x ≤ g x₀ / 2}
  set F' := {x | x ∈ F ∧ ∃ ξ : E, ∀ y ∈ ball (0 : E) 3, Γ x + ⟪ξ, y - x⟫ ≤ Γ y}
  set ψ := (closedBall (0 : E) 1).indicator fun y ↦ ENNReal.ofReal (max (a y) 0 + ε) ^ d
  have hslopes : closedBall (0 : E) (-g x₀ / 7) ⊆ subdiff (ball 0 3) Γ F' := fun η hη ↦
    let ⟨x, hxF, hsupp⟩ := closedBall_subset_subdiff_abpContact hg hg0 hx₀ hgx₀ hη
    ⟨x, ⟨hxF, η, hsupp⟩, hsupp⟩
  choose! ξ hξ using fun x (hx : x ∈ F') ↦ hx.2
  -- admissible radii: small, inside `B₁`, with a small oscillation of `a`, and pinched
  have hrad (x) (hx : x ∈ F') := exists_radius_of_eventually
    (P := fun r A ↦ ∀ y ∈ ball x (2 * r), Γ y ≤ Γ x + ⟪ξ x, y - x⟫ + A * r ^ 2)
    (isOpen_ball.mem_nhds hx.1.1.1)
    (ha.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hx.1.1.1) ball_subset_closedBall))
    (hpinch x hx.1.1 (ξ x) (hξ x hx)) hε hδ
  choose! r hr0 hrδ hrb hrp using hrad
  obtain ⟨u, huF', hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    F' id (fun x ↦ r x / 6) δ hrδ 5 (by norm_num)
  have hmem (i : u) : (i : E) ∈ F' := huF' i.property
  have hpos (i : u) : 0 < r i := hr0 i (hmem i)
  have : Countable u := (hdisj.mono fun _ ↦ ball_subset_closedBall).countable_of_isOpen
    (fun _ _ ↦ isOpen_ball) (fun b hb ↦ nonempty_ball.2 (by linarith [hr0 b (huF' hb)]))
  -- the covering bound applied to the Vitali subfamily
  have hsum := ofReal_pow_le_tsum_of_cover (by linarith : 0 ≤ -g x₀ / 7) hslopes
    (fun i : u ↦ (i : E)) (fun i ↦ ξ i) (fun i ↦ r i) (fun i ↦ a i + ε / 2) hpos
    (fun i y hy ↦ ball_subset_ball (by norm_num)
      (hrb i (hmem i) y (ball_subset_ball (by linarith [hpos i]) hy)).1)
    (fun i ↦ hξ i (hmem i)) (fun i ↦ hrp i (hmem i)) (fun x hx ↦ by
      obtain ⟨b, hb, hsub⟩ := hcov x hx
      exact Set.mem_iUnion.2 ⟨⟨b, hb⟩, closedBall_subset_ball (by linarith [hr0 b (huF' hb)])
        (hsub (mem_closedBall_self (by linarith [hr0 x hx])))⟩)
  -- each Vitali term is controlled by the integral over its (disjoint) core
  have hterm (i : u) : ENNReal.ofReal ((a i + ε / 2) * r i) ^ d * volume (ball (0 : E) 1)
      ≤ ENNReal.ofReal 6 ^ d * ∫⁻ y in ball (i : E) (r i / 6), ψ y := by
    refine ofReal_mul_pow_mul_volume_le (hpos i) fun y hy ↦ ?_
    obtain ⟨hy1, hy2⟩ := hrb i (hmem i) y (ball_subset_ball (by linarith [hpos i]) hy)
    rw [show ψ y = _ from Set.indicator_of_mem (ball_subset_closedBall hy1) _]
    gcongr ENNReal.ofReal ?_ ^ d
    linarith [le_max_left (a y) 0, (abs_lt.1 hy2).1]
  have hdisj' : Pairwise (Function.onFun Disjoint fun i : u ↦ ball (i : E) (r i / 6)) :=
    fun i j hij ↦ (hdisj i.property j.property (Subtype.coe_injective.ne hij)).mono
      ball_subset_closedBall ball_subset_closedBall
  have hunion : (⋃ i : u, ball (i : E) (r i / 6)) ⊆ cthickening δ F :=
    Set.iUnion_subset fun i y hy ↦ mem_cthickening_of_dist_le y i δ F (hmem i).1
      ((mem_ball.1 hy).le.trans (hrδ i (hmem i)))
  calc ENNReal.ofReal (-g x₀ / 7) ^ d * volume (ball (0 : E) 1)
      ≤ ∑' i : u, ENNReal.ofReal ((a i + ε / 2) * r i) ^ d * volume (ball (0 : E) 1) := by
        rw [ENNReal.tsum_mul_right]
        gcongr
    _ ≤ ∑' i : u, ENNReal.ofReal 6 ^ d * ∫⁻ y in ball (i : E) (r i / 6), ψ y := tsum_le_tsum hterm
    _ = ENNReal.ofReal 6 ^ d * ∫⁻ y in ⋃ i : u, ball (i : E) (r i / 6), ψ y := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj']
    _ ≤ _ := by gcongr

/-- **Integral form before the normalization.** Under the pinching hypothesis,
`(−g x₀/7)^d |B₁| ≤ 6^d ∫_F (a⁺)^d`, where `F = {x ∈ contact | g x ≤ g x₀/2}`. -/
private theorem abp_integral_deep {g a : E → ℝ} (hg : ContinuousOn g (closedBall 0 1))
    (hg0 : ∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y)
    (ha : ContinuousOn a (closedBall 0 1))
    (hpinch : ∀ x ∈ abpContact g, ∀ ξ₀ : E,
      (∀ y ∈ ball (0 : E) 3,
        convexEnvelope (ball 0 3) g x + ⟪ξ₀, y - x⟫ ≤ convexEnvelope (ball 0 3) g y) →
      ∀ᶠ r in 𝓝[>] 0, ∀ A : ℝ, (∀ z ∈ ball x (4 * r), a z ≤ A) →
        ∀ y ∈ ball x (2 * r), convexEnvelope (ball 0 3) g y ≤
          convexEnvelope (ball 0 3) g x + ⟪ξ₀, y - x⟫ + A * r ^ 2)
    {x₀ : E} (hx₀ : x₀ ∈ ball (0 : E) 1) (h : g x₀ < 0) :
    ENNReal.ofReal (-g x₀ / 7) ^ d * volume (ball (0 : E) 1) ≤ ENNReal.ofReal 6 ^ d *
      ∫⁻ y in {x | x ∈ abpContact g ∧ g x ≤ g x₀ / 2}, ENNReal.ofReal (max (a y) 0) ^ d := by
  refine le_setLIntegral_of_cthickening_add (by finiteness)
    ((isCompact_closedBall (0 : E) 1).of_isClosed_subset
      (isClosed_abpContact_le hg hg0 (by linarith)) fun x hx ↦ ball_subset_closedBall hx.1.1)
    (isCompact_closedBall (0 : E) 1) (fun x hx ↦ ball_subset_closedBall hx.1.1)
    (f := fun y ↦ max (a y) 0) (by fun_prop) fun ε hε δ hδ ↦ ?_
  rw [← setLIntegral_indicator measurableSet_closedBall]
  exact abp_integral_cover hg hg0 ha hpinch hx₀ h hε hδ

variable (d) in
/-- **ABP, integral form.** -/
theorem abp_integral (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g a : E → ℝ), ContinuousOn g (closedBall 0 1) →
      (∀ y ∈ ball (0 : E) 3, y ∉ ball (0 : E) 1 → 0 ≤ g y) → ContinuousOn a (closedBall 0 1) →
      (∀ x₀ ∈ abpContact g, ∀ ξ₀ : E,
        (∀ y ∈ ball (0 : E) 3,
          convexEnvelope (ball 0 3) g x₀ + ⟪ξ₀, y - x₀⟫ ≤ convexEnvelope (ball 0 3) g y) →
        ∀ᶠ r in 𝓝[>] 0, ∀ A : ℝ, (∀ z ∈ ball x₀ (4 * r), a z ≤ A) →
          ∀ y ∈ ball x₀ (2 * r), convexEnvelope (ball 0 3) g y ≤
            convexEnvelope (ball 0 3) g x₀ + ⟪ξ₀, y - x₀⟫ + A * r ^ 2) →
      ∀ x₀ ∈ ball (0 : E) 1,
        ENNReal.ofReal (max (-g x₀) 0) ≤
          ENNReal.ofReal C * eLpNorm (fun y ↦ max (a y) 0) d (volume.restrict (abpContact g)) := by
  set ω := volume (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos volume (0 : E) one_pos).ne'
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  set κ : ℝ≥0∞ := ω ^ ((d : ℝ)⁻¹)
  have hκ0 : κ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hω0) hωt).ne'
  have hκt : κ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hωt
  have hκ : κ ^ d = ω := ENNReal.rpow_inv_natCast_pow hd.ne' ω
  have hct : 42 * κ⁻¹ ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 hκ0)
  refine ⟨(42 * κ⁻¹).toReal, ENNReal.toReal_pos (mul_ne_zero (by norm_num)
    (ENNReal.inv_ne_zero.2 hκt)) hct, fun g a hg hg0 ha hpinch x₀ hx₀ ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hct]
  rcases le_or_gt 0 (g x₀) with h | h
  · rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    exact bot_le
  set N := eLpNorm (fun y ↦ max (a y) 0) d (volume.restrict (abpContact g))
  have hN : N ^ d = ∫⁻ y in abpContact g, ENNReal.ofReal (max (a y) 0) ^ d := by
    have hm : AEStronglyMeasurable a (volume.restrict (abpContact g)) :=
      (ha.aestronglyMeasurable measurableSet_closedBall).mono_measure
        (Measure.restrict_mono_set _ fun _ hy ↦ ball_subset_closedBall hy.1)
    exact eLpNorm_max_zero_pow_eq_lintegral hd.ne' hm
  have h7 : ENNReal.ofReal (-g x₀ / 7) ≤ κ⁻¹ * (6 * N) := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hκ0) (Or.inl hκt),
      ← ENNReal.pow_le_pow_left_iff hd.ne', mul_pow, mul_pow, hκ, hN, ← ENNReal.ofReal_ofNat]
    exact (abp_integral_deep hg hg0 ha hpinch hx₀ h).trans (by gcongr; exact fun x hx ↦ hx.1)
  calc ENNReal.ofReal (max (-g x₀) 0) = 7 * ENNReal.ofReal (-g x₀ / 7) := by
        rw [max_eq_left (by linarith), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          mul_div_cancel₀ _ (by norm_num)]
    _ ≤ 7 * (κ⁻¹ * (6 * N)) := by gcongr
    _ = _ := by ring

end EllipticRegularity

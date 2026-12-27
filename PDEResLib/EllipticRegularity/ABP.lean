import PDEResLib.Toolkit.Calculus.Convex.ConvexEnvelope
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.WithDensity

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

The pinching itself is the PDE input: `Abstract/Elliptic/Viscosity/ABP.lean` proves it for second-order viscosity
supersolutions (`a = C f⁺`); the nonlocal theory (Caffarelli–Silvestre) proves a covering by
pinched balls and uses `abp_cover`. `C = C(d)`.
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
  have hD : ∀ x ∈ ball (0 : E) 3, ∀ y ∈ ball (0 : E) 3, dist x y ≤ 6 := fun x hx y hy => by
    rw [mem_ball_zero_iff] at hx hy
    linarith [dist_le_norm_add_norm x y]
  have hξ' : ξ ∈ ball (0 : E) (-g x₀ / 6) := closedBall_subset_ball (by linarith) hξ
  obtain ⟨x, ⟨hxK, hΓx, hgx⟩, hsupp⟩ := ball_subset_subdiff_contact (isCompact_closedBall 0 1) h13
    hD hg (fun y hy => hg0 y hy.1 fun h => hy.2 (ball_subset_closedBall h))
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
  have hc : ContinuousOn (fun x => (convexEnvelope (ball 0 3) g x - g x, g x))
      (closedBall (0 : E) 1) :=
    ((continuousOn_convexEnvelope_closedBall hg hg0).sub hg).prodMk hg
  convert hc.preimage_isClosed_of_isClosed isClosed_closedBall
    ((isClosed_singleton (x := (0 : ℝ))).prod (isClosed_Iic (a := m))) using 1
  ext x
  simp only [abpContact, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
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
  have hω0 : ω ≠ 0 := (measure_closedBall_pos volume (0 : E) one_pos).ne'
  have hωt : ω ≠ ∞ := measure_closedBall_lt_top.ne
  have hsub : subdiff s Γ S ⊆ ⋃ i, subdiff s Γ (ball (x i) (r i)) := by
    rintro η ⟨y, hy, hη⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hy)
    exact Set.mem_iUnion.2 ⟨i, y, hi, hη⟩
  have hterm : ∀ i, volume (subdiff s Γ (ball (x i) (r i))) ≤
      ENNReal.ofReal (A i * r i) ^ d * ω := by
    intro i
    have hA : 0 ≤ A i * r i := by
      have h := hpinch i (x i) (mem_ball_self (by linarith [hr i]))
      rw [sub_self, inner_zero_right, add_zero, le_add_iff_nonneg_right] at h
      by_contra hneg
      nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) (hr i)]
    have h := volume_subdiff_ball_le (hr i) (hs i) (hsupp i) (hpinch i)
    rwa [show A i * r i ^ 2 / r i = A i * r i by field_simp [(hr i).ne'],
      ENNReal.ofReal_pow hA] at h
  refine (ENNReal.mul_le_mul_iff_left hω0 hωt).1 ?_
  calc ENNReal.ofReal ρ ^ d * ω = volume (closedBall (0 : E) ρ) := by
        rw [Measure.addHaar_closedBall' volume 0 hρ, finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow hρ]
    _ ≤ volume (⋃ i, subdiff s Γ (ball (x i) (r i))) := measure_mono (hS.trans hsub)
    _ ≤ ∑' i, volume (subdiff s Γ (ball (x i) (r i))) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (A i * r i) ^ d * ω := ENNReal.tsum_le_tsum hterm
    _ = (∑' i, ENNReal.ofReal (A i * r i) ^ d) * ω := ENNReal.tsum_mul_right

variable (d) in
/-- **ABP, covering form.** -/
theorem abp_cover (hd : 0 < d) :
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
        ENNReal.ofReal (max (-g x₀) 0) ^ d ≤ ENNReal.ofReal C * ∑' i, ENNReal.ofReal (A i * r i) ^ d := by
  refine ⟨7 ^ d, by positivity, ?_⟩
  intro g hg hg0 ι _ x ξ r A hx hr hr1 hsupp hpinch hcov x₀ hx₀
  rcases le_or_gt 0 (g x₀) with h | h
  · rw [max_eq_right (by linarith), ENNReal.ofReal_zero, zero_pow hd.ne']
    exact bot_le
  have hs : ∀ i, ball (x i) (2 * r i) ⊆ ball 0 3 := fun i => ball_subset_ball' <| by
    have := mem_ball_zero_iff.1 (hx i)
    rw [dist_zero_right]
    linarith [hr1 i]
  have key := ofReal_pow_le_tsum_of_cover (by linarith : 0 ≤ -g x₀ / 7)
    ((closedBall_subset_subdiff_abpContact hg hg0 hx₀ h).trans (subdiff_mono fun y hy => hy.1))
    x ξ r A hr hs hsupp hpinch hcov
  rw [max_eq_left (by linarith)]
  calc ENNReal.ofReal (-g x₀) ^ d = ENNReal.ofReal (7 ^ d) * ENNReal.ofReal (-g x₀ / 7) ^ d := by
        rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf
    _ ≤ _ := by gcongr

/-! ### The integral form: limits and the Vitali covering -/

/-- **Shrinking neighbourhoods.** If `K ≤ c ∫_{N_δ(F)} ψ` for every `δ > 0`, with `F` closed and
`ψ` integrable, then `K ≤ c ∫_F ψ`. -/
theorem le_setLIntegral_of_cthickening {K c : ℝ≥0∞} (hc : c ≠ ∞) {F : Set E} (hF : IsClosed F)
    {ψ : E → ℝ≥0∞} (hψ : ∫⁻ y, ψ y ≠ ∞)
    (h : ∀ δ > 0, K ≤ c * ∫⁻ y in cthickening δ F, ψ y) : K ≤ c * ∫⁻ y in F, ψ y := by
  have hν : ∀ S, MeasurableSet S → volume.withDensity ψ S = ∫⁻ y in S, ψ y :=
    fun S hS => withDensity_apply _ hS
  have ht := tendsto_measure_cthickening_of_isClosed (μ := volume.withDensity ψ)
    ⟨1, one_pos, by
      rw [hν _ isClosed_cthickening.measurableSet]
      exact ne_top_of_le_ne_top hψ (setLIntegral_le_lintegral _ _)⟩ hF
  rw [hν F hF.measurableSet] at ht
  refine ge_of_tendsto (ENNReal.Tendsto.const_mul (ht.mono_left nhdsWithin_le_nhds) (Or.inr hc))
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun δ hδ => ?_)
  rw [hν _ isClosed_cthickening.measurableSet]
  exact h δ hδ

/-- **Removing the `+ ε`.** For `f` continuous and bounded above on a measurable `F` of finite
measure, if `K ≤ c ∫_F (f + ε)^d` for every `ε > 0` then `K ≤ c ∫_F f^d`. -/
theorem le_setLIntegral_of_add {K c : ℝ≥0∞} (hc : c ≠ ∞) {F : Set E} (hF : MeasurableSet F)
    (hFfin : volume F ≠ ∞) {f : E → ℝ} (hf : ContinuousOn f F) {B : ℝ} (hB : ∀ y ∈ F, f y ≤ B)
    (h : ∀ ε > 0, K ≤ c * ∫⁻ y in F, ENNReal.ofReal (f y + ε) ^ d) :
    K ≤ c * ∫⁻ y in F, ENNReal.ofReal (f y) ^ d := by
  have hpw : Continuous fun t : ℝ => ENNReal.ofReal t ^ d :=
    (ENNReal.continuous_pow d).comp ENNReal.continuous_ofReal
  have hε0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
  have hDCT : Tendsto (fun n : ℕ => ∫⁻ y in F, ENNReal.ofReal (f y + 1 / ((n : ℝ) + 1)) ^ d)
      atTop (𝓝 (∫⁻ y in F, ENNReal.ofReal (f y) ^ d)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal (B + 1) ^ d)
      (fun n => (hpw.comp_continuousOn (hf.add continuousOn_const)).aemeasurable hF)
      (fun n => ae_restrict_of_forall_mem hF fun y hy => ?_) ?_ ?_
    · exact pow_le_pow_left₀ (by positivity)
        (ENNReal.ofReal_le_ofReal (by linarith [hB y hy, hε1 n])) d
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hFfin
    · refine Eventually.of_forall fun y => ?_
      have h0 := (tendsto_const_nhds (x := f y)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h0
      exact (hpw.tendsto (f y)).comp h0
  exact ge_of_tendsto' (ENNReal.Tendsto.const_mul hDCT (Or.inr hc)) fun n => h _ (hε0 n)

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
        (closedBall (0 : E) 1).indicator (fun y => ENNReal.ofReal (max (a y) 0 + ε) ^ d) y := by
  set Γ := convexEnvelope (ball (0 : E) 3) g
  set F := {x | x ∈ abpContact g ∧ g x ≤ g x₀ / 2}
  set F' := {x | x ∈ F ∧ ∃ ξ : E, ∀ y ∈ ball (0 : E) 3, Γ x + ⟪ξ, y - x⟫ ≤ Γ y}
  have hslopes : closedBall (0 : E) (-g x₀ / 7) ⊆ subdiff (ball 0 3) Γ F' := by
    intro η hη
    obtain ⟨x, hxF, hsupp⟩ := closedBall_subset_subdiff_abpContact hg hg0 hx₀ hgx₀ hη
    exact ⟨x, ⟨hxF, η, hsupp⟩, hsupp⟩
  obtain ⟨η₀, hη₀, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) 1).uniformContinuousOn_of_continuous ha) (ε / 2) (by positivity)
  choose! ξ hξ using fun x (hx : x ∈ F') => hx.2
  -- admissible radii: small, inside `B₁`, below the modulus of continuity, and pinched at `6ρ`
  have hrad : ∀ x ∈ F', ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ball x (4 * (6 * ρ)) ⊆ ball 0 1 ∧
      4 * (6 * ρ) < η₀ ∧ ∀ A : ℝ, (∀ z ∈ ball x (4 * (6 * ρ)), a z ≤ A) →
        ∀ y ∈ ball x (2 * (6 * ρ)), Γ y ≤ Γ x + ⟪ξ x, y - x⟫ + A * (6 * ρ) ^ 2 := by
    intro x hx
    obtain ⟨u, hu, hPu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hpinch x hx.1.1 (ξ x) (hξ x hx))
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx.1.1.1
    set m := min (min δ (u / 6)) (min ((1 - ‖x‖) / 24) (η₀ / 24))
    have hm : 0 < m := lt_min (lt_min hδ (div_pos hu (by norm_num)))
      (lt_min (div_pos (by linarith) (by norm_num)) (by positivity))
    have hm1 : m ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : m ≤ u / 6 := (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : m ≤ (1 - ‖x‖) / 24 := (min_le_right _ _).trans (min_le_left _ _)
    have hm4 : m ≤ η₀ / 24 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨m / 2, by linarith, by linarith, ball_subset_ball' ?_, by linarith,
      hPu ⟨by linarith, by linarith⟩⟩
    rw [dist_zero_right]
    linarith
  choose! ρ hρ using hrad
  obtain ⟨u, huF', hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    F' id ρ δ (fun x hx => (hρ x hx).2.1) 5 (by norm_num)
  have hmem : ∀ i : u, (i : E) ∈ F' := fun i => huF' i.2
  have hcount : u.Countable := (hdisj.mono fun _ => ball_subset_closedBall).countable_of_isOpen
    (fun _ _ => isOpen_ball) fun b hb => nonempty_ball.2 (hρ b (huF' hb)).1
  have : Countable u := hcount.to_subtype
  -- the covering bound applied to the Vitali subfamily
  have hsum := ofReal_pow_le_tsum_of_cover (by linarith : 0 ≤ -g x₀ / 7) hslopes
    (fun i : u => (i : E)) (fun i => ξ i) (fun i => 6 * ρ i) (fun i => a i + ε / 2)
    (fun i => by have := (hρ i (hmem i)).1; positivity)
    (fun i => (ball_subset_ball (by linarith [(hρ i (hmem i)).1])).trans
      ((hρ i (hmem i)).2.2.1.trans (ball_subset_ball (by norm_num))))
    (fun i => hξ i (hmem i))
    (fun i => (hρ i (hmem i)).2.2.2.2 _ fun z hz => by
      obtain ⟨-, -, hball, hη, -⟩ := hρ i (hmem i)
      have := hunif z (ball_subset_closedBall (hball hz)) i
        (ball_subset_closedBall (hball (mem_ball_self (by linarith [(hρ i (hmem i)).1]))))
        ((mem_ball.1 hz).trans hη)
      rw [Real.dist_eq, abs_lt] at this
      linarith)
    (fun x hx => by
      obtain ⟨b, hb, hsub⟩ := hcov x hx
      refine Set.mem_iUnion.2 ⟨⟨b, hb⟩, ?_⟩
      exact closedBall_subset_ball (by linarith [(hρ b (huF' hb)).1])
        (hsub (mem_closedBall_self (hρ x hx).1.le)))
  -- each Vitali term is controlled by the integral over its (disjoint) core
  have hterm : ∀ i : u, ENNReal.ofReal ((a i + ε / 2) * (6 * ρ i)) ^ d * volume (ball (0 : E) 1)
      ≤ ENNReal.ofReal 6 ^ d * ∫⁻ y in ball (i : E) (ρ i),
        (closedBall (0 : E) 1).indicator (fun y => ENNReal.ofReal (max (a y) 0 + ε) ^ d) y := by
    intro i
    obtain ⟨hρ0, -, hball, hη, -⟩ := hρ i (hmem i)
    have hvol : volume (ball (i : E) (ρ i)) = ENNReal.ofReal (ρ i) ^ d * volume (ball (0 : E) 1) := by
      rw [Measure.addHaar_ball_of_pos volume _ hρ0, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hρ0.le]
    have hlow : ENNReal.ofReal (a i + ε / 2) ^ d * volume (ball (i : E) (ρ i)) ≤
        ∫⁻ y in ball (i : E) (ρ i),
          (closedBall (0 : E) 1).indicator (fun y => ENNReal.ofReal (max (a y) 0 + ε) ^ d) y := by
      rw [← setLIntegral_const]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
      have hy1 : y ∈ ball (0 : E) 1 := hball (ball_subset_ball (by linarith) hy)
      have := hunif i (ball_subset_closedBall (hball (mem_ball_self (by positivity)))) y
        (ball_subset_closedBall hy1)
        (by rw [dist_comm]; exact (mem_ball.1 hy).trans (by linarith))
      rw [Real.dist_eq, abs_lt] at this
      rw [Set.indicator_of_mem (ball_subset_closedBall hy1)]
      exact pow_le_pow_left₀ (by positivity)
        (ENNReal.ofReal_le_ofReal (by linarith [le_max_left (a y) 0])) d
    calc ENNReal.ofReal ((a i + ε / 2) * (6 * ρ i)) ^ d * volume (ball (0 : E) 1)
        = ENNReal.ofReal 6 ^ d * (ENNReal.ofReal (a i + ε / 2) ^ d *
            volume (ball (i : E) (ρ i))) := by
          rw [hvol, ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul (by norm_num)]
          ring
      _ ≤ _ := by gcongr
  have hdisj' : Pairwise (Function.onFun Disjoint fun i : u => ball (i : E) (ρ i)) := fun i j hij =>
    (hdisj i.2 j.2 (Subtype.coe_injective.ne hij)).mono ball_subset_closedBall
      ball_subset_closedBall
  have hunion : (⋃ i : u, ball (i : E) (ρ i)) ⊆ cthickening δ F :=
    Set.iUnion_subset fun i y hy => mem_cthickening_of_dist_le y i δ F (hmem i).1
      ((mem_ball.1 hy).le.trans (hρ i (hmem i)).2.1)
  calc ENNReal.ofReal (-g x₀ / 7) ^ d * volume (ball (0 : E) 1)
      ≤ (∑' i : u, ENNReal.ofReal ((a i + ε / 2) * (6 * ρ i)) ^ d) * volume (ball (0 : E) 1) := by
        gcongr
    _ = ∑' i : u, ENNReal.ofReal ((a i + ε / 2) * (6 * ρ i)) ^ d * volume (ball (0 : E) 1) :=
        ENNReal.tsum_mul_right.symm
    _ ≤ ∑' i : u, ENNReal.ofReal 6 ^ d * ∫⁻ y in ball (i : E) (ρ i),
          (closedBall (0 : E) 1).indicator (fun y => ENNReal.ofReal (max (a y) 0 + ε) ^ d) y :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal 6 ^ d * ∫⁻ y in ⋃ i : u, ball (i : E) (ρ i),
          (closedBall (0 : E) 1).indicator (fun y => ENNReal.ofReal (max (a y) 0 + ε) ^ d) y := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun _ => measurableSet_ball) hdisj']
    _ ≤ _ := by gcongr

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
          ENNReal.ofReal C * eLpNorm (fun y => max (a y) 0) d (volume.restrict (abpContact g)) := by
  set ω := volume (ball (0 : E) 1)
  have hω0 : ω ≠ 0 := (measure_ball_pos volume (0 : E) one_pos).ne'
  have hωt : ω ≠ ∞ := measure_ball_lt_top.ne
  set c : ℝ≥0∞ := 42 * (ω ^ ((d : ℝ)⁻¹))⁻¹
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (pos_iff_ne_zero.2 hω0) hωt).ne')
  have hc0 : c ≠ 0 := mul_ne_zero (by norm_num)
    (ENNReal.inv_ne_zero.2 (ENNReal.rpow_ne_top_of_nonneg (by positivity) hωt))
  refine ⟨c.toReal, ENNReal.toReal_pos hc0 hct, ?_⟩
  intro g a hg hg0 ha hpinch x₀ hx₀
  rw [ENNReal.ofReal_toReal hct]
  rcases le_or_gt 0 (g x₀) with h | h
  · rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    exact bot_le
  set F := {x | x ∈ abpContact g ∧ g x ≤ g x₀ / 2}
  have hF : IsClosed F := isClosed_abpContact_le hg hg0 (by linarith)
  have hFB : F ⊆ closedBall 0 1 := fun x hx => ball_subset_closedBall hx.1.1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image ha
  have h6 : ENNReal.ofReal 6 ^ d ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- the two limits `δ → 0` and `ε → 0`
  have key : ENNReal.ofReal (-g x₀ / 7) ^ d * ω ≤
      ENNReal.ofReal 6 ^ d * ∫⁻ y in F, ENNReal.ofReal (max (a y) 0) ^ d := by
    refine le_setLIntegral_of_add h6 hF.measurableSet
      (measure_ne_top_of_subset hFB measure_closedBall_lt_top.ne)
      ((continuous_id.max continuous_const).comp_continuousOn (ha.mono hFB)) (B := max B 0)
      (fun y hy => max_le_max (hB ⟨y, hFB hy, rfl⟩) le_rfl) fun ε hε => ?_
    have hfin : ∫⁻ y, (closedBall (0 : E) 1).indicator
        (fun y => ENNReal.ofReal (max (a y) 0 + ε) ^ d) y ≠ ∞ := by
      rw [lintegral_indicator measurableSet_closedBall]
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in closedBall (0 : E) 1,
        ENNReal.ofReal (max B 0 + ε) ^ d) ?_
        (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy => ?_))
      · rw [setLIntegral_const]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          measure_closedBall_lt_top.ne
      · exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal
          (by linarith [max_le_max (hB ⟨y, hy, rfl⟩) (le_refl (0 : ℝ))])) d
    have := le_setLIntegral_of_cthickening h6 hF hfin
      fun δ hδ => abp_integral_cover hg hg0 ha hpinch hx₀ h hε hδ
    rwa [setLIntegral_congr_fun hF.measurableSet
      (fun y hy => Set.indicator_of_mem (hFB hy) _)] at this
  have key2 : ENNReal.ofReal (-g x₀) ^ d * ω ≤
      42 ^ d * ∫⁻ y in abpContact g, ENNReal.ofReal (max (a y) 0) ^ d := by
    calc ENNReal.ofReal (-g x₀) ^ d * ω
        = ENNReal.ofReal 7 ^ d * (ENNReal.ofReal (-g x₀ / 7) ^ d * ω) := by
          rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
      _ ≤ ENNReal.ofReal 7 ^ d * (ENNReal.ofReal 6 ^ d *
            ∫⁻ y in abpContact g, ENNReal.ofReal (max (a y) 0) ^ d) := by
          gcongr (ENNReal.ofReal 7) ^ d * ?_
          exact key.trans (by gcongr; exact fun x (hx : x ∈ F) => hx.1)
      _ = _ := by
          rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  -- `d`-th powers: `‖a⁺‖_d^d = ∫ (a⁺)^d` and `c^d = 42^d / |B₁|`
  have hN : eLpNorm (fun y => max (a y) 0) d (volume.restrict (abpContact g)) ^ d =
      ∫⁻ y in abpContact g, ENNReal.ofReal (max (a y) 0) ^ d := by
    have hm : AEStronglyMeasurable a (volume.restrict (abpContact g)) :=
      (ha.aestronglyMeasurable measurableSet_closedBall).mono_measure
        (Measure.restrict_mono_set _ fun _ hy => ball_subset_closedBall hy.1)
    have hmax : Continuous (fun r : ℝ => max r 0) := continuous_id.max continuous_const
    have := eLpNorm_nnreal_pow_eq_lintegral (f := fun y => max (a y) 0)
      (μ := volume.restrict (abpContact g)) (p := (d : ℝ≥0)) (by exact_mod_cast hd.ne')
      (hmax.comp_aestronglyMeasurable hm)
    simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at this
    rw [this]
    simp_rw [Real.enorm_of_nonneg (le_max_right _ _)]
  have hcd : c ^ d = 42 ^ d * ω⁻¹ := by
    have hω1 : (ω ^ ((d : ℝ)⁻¹)) ^ d = ω := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by exact_mod_cast hd.ne'),
        ENNReal.rpow_one]
    rw [mul_pow, ← ENNReal.inv_pow, hω1]
  rw [max_eq_left (by linarith), ← ENNReal.pow_le_pow_left_iff hd.ne', mul_pow, hcd, hN]
  calc ENNReal.ofReal (-g x₀) ^ d
      ≤ 42 ^ d * (∫⁻ y in abpContact g, ENNReal.ofReal (max (a y) 0) ^ d) / ω :=
        (ENNReal.le_div_iff_mul_le (Or.inl hω0) (Or.inl hωt)).2 key2
    _ = _ := by rw [div_eq_mul_inv]; ring

end EllipticRegularity

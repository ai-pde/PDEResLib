import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Kato's two-norm scheme for local existence

The fixed-point scheme behind local well-posedness of quasilinear evolution equations (the first,
"two-norm" part of Kato's method). Because of a loss of derivatives, the solution map of the
linearized problem is a contraction only in a **weak** space `Y` (e.g. `L²`), while its invariant
set is a ball of a **strong** space `X` (e.g. `Hˢ`). If that ball is closed in `Y`, the continuous
`Y`-valued paths staying in it form a complete metric space, and Banach's fixed-point theorem
applies.

## Main definitions

* `Kato.paths T K` — the paths `g ∈ C([0,T]; Y)` with `g(t) ∈ K` for all `t`;
* `Kato.lift ι hT g` — the `X`-valued function `t ↦ ι⁻¹ (g(t))` (constant outside `[0,T]`).

## Main statements

* `Kato.isComplete_paths` — `paths T K` is complete if `K` is closed in `Y`;
* `Kato.exists_fixedPoint_small_time` — **Kato's scheme**: if the maps `Φ T` send `paths T K` into
  itself for `T ≤ τ` and are Lipschitz with constant `C T` there, then for every
  `0 < T ≤ lifespan τ C = min τ (1 / (2 (C + 1)))` there is a unique fixed point in `paths T K`
  (quantitative lifespan; `lifespan_pos`);
* `Kato.mem_of_ae_mem`, `Kato.dist_le_of_ae` — passing from a.e. statements on `(0,T]` to
  statements for every `t ∈ [0,T]` for continuous paths (closed targets, sup distances);
* `Kato.stronglyMeasurable_lift` — the lift is strongly measurable if there are continuous
  approximations `P N : Y → X` with `P N (ι x) → x`;
* `Kato.lift_mem`, `Kato.ae_eq_lift` — bounds for the lift and identification of `X`-valued
  functions represented by a path.

No PDE enters: `X` and `Y` are arbitrary (`Y` complete metric), and the PDE supplies the solution
map of its linearized problem together with an energy bound (invariance) and a difference estimate
(contraction).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

noncomputable section

namespace Kato

variable {Y : Type*} [MetricSpace Y]

/-- The continuous paths `g : [0,T] → Y` with values in `K`. -/
def paths (T : ℝ) (K : Set Y) : Set C(Icc (0 : ℝ) T, Y) := {g | ∀ t, g t ∈ K}

/-- A continuous path is in `paths T K` exactly when it stays in `K`. -/
theorem mem_paths {T : ℝ} {K : Set Y} {g : C(Icc (0 : ℝ) T, Y)} :
    g ∈ paths T K ↔ ∀ t, g t ∈ K := Iff.rfl

/-- The constant path at a point of `K` lies in `paths T K`. -/
theorem const_mem_paths {T : ℝ} {K : Set Y} {y : Y} (hy : y ∈ K) :
    ContinuousMap.const (Icc (0 : ℝ) T) y ∈ paths T K := fun _ ↦ hy

/-- Paths taking values in a closed subset of a complete normed space form a complete set. -/
theorem isComplete_paths [CompleteSpace Y] (T : ℝ) {K : Set Y} (hK : IsClosed K) :
    IsComplete (paths T K) := by
  have : paths T K = ⋂ t, (fun g : C(Icc (0 : ℝ) T, Y) ↦ g t) ⁻¹' K := by
    ext g; simp [paths]
  rw [this]
  exact (isClosed_iInter fun t ↦ hK.preimage (continuous_eval_const t)).isComplete

/-- The lifespan `min τ (1 / (2 (C + 1)))` of Kato's scheme; it is positive for `τ > 0`, `C ≥ 0`. -/
def lifespan (τ C : ℝ) : ℝ := min τ (1 / (2 * (C + 1)))

/-- The lifespan is positive. -/
theorem lifespan_pos {τ C : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) : 0 < lifespan τ C := by
  unfold lifespan
  exact lt_min hτ (by positivity)

/-- **Kato's two-norm scheme.** Let the maps `Φ T` of paths leave `paths T K` invariant for
`0 < T ≤ τ` and be Lipschitz there with constant `C T`. Then for **every** `0 < T ≤ lifespan τ C`
there is a unique fixed point of `Φ T` in `paths T K`. -/
theorem exists_fixedPoint_small_time [CompleteSpace Y] {K : Set Y} (hK : IsClosed K)
    (hne : K.Nonempty) {τ C : ℝ} (hC : 0 ≤ C)
    (Φ : ∀ T : ℝ, C(Icc (0 : ℝ) T, Y) → C(Icc (0 : ℝ) T, Y))
    (hmaps : ∀ T, 0 < T → T ≤ τ → MapsTo (Φ T) (paths T K) (paths T K))
    (hlip : ∀ T, 0 < T → T ≤ τ → ∀ g₁ ∈ paths T K, ∀ g₂ ∈ paths T K,
      dist (Φ T g₁) (Φ T g₂) ≤ C * T * dist g₁ g₂)
    {T : ℝ} (hT : 0 < T) (hTl : T ≤ lifespan τ C) :
    ∃ g ∈ paths T K, Φ T g = g ∧ ∀ g' ∈ paths T K, Φ T g' = g' → g' = g := by
  have hTτ : T ≤ τ := hTl.trans (min_le_left _ _)
  have hT2 : T ≤ 1 / (2 * (C + 1)) := hTl.trans (min_le_right _ _)
  have hq0 : 0 ≤ C * T := mul_nonneg hC hT.le
  have hq1 : C * T < 1 := by
    have h1 : C * T ≤ C * (1 / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hT2 hC
    have h2 : C * (1 / (2 * (C + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  have hmapsT := hmaps T hT hTτ
  have hcontr : ContractingWith ⟨C * T, hq0⟩ (hmapsT.restrict (Φ T) _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    · change (C * T : ℝ) < 1
      exact hq1
    · simp only [MapsTo.restrict, Subtype.dist_eq]
      exact hlip T hT hTτ _ g₁.property _ g₂.property
  obtain ⟨y, hy⟩ := hne
  obtain ⟨g, hg, hfix, -⟩ := hcontr.exists_fixedPoint' (isComplete_paths T hK) hmapsT
    (const_mem_paths hy) (edist_ne_top _ _)
  refine ⟨g, hg, hfix.eq, fun g' hg' hfix' ↦ ?_⟩
  have hd := hlip T hT hTτ g' hg' g hg
  rw [hfix', hfix.eq] at hd
  have h0 : dist g' g ≤ 0 := by nlinarith [dist_nonneg (x := g') (y := g)]
  exact dist_le_zero.1 h0

/-! ### From almost every time to every time -/

/-- A continuous `Y`-valued function on `[0,T]` that lies in a closed set for a.e. `t ∈ (0,T]` lies
in it for every `t ∈ [0,T]`. -/
theorem mem_of_ae_mem {T : ℝ} (hT : 0 < T) {φ : ℝ → Y} (hφ : ContinuousOn φ (Icc 0 T))
    {K : Set Y} (hK : IsClosed K) (h : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), φ t ∈ K) :
    ∀ t ∈ Icc 0 T, φ t ∈ K := by
  have hpos : volume (Ioc (0 : ℝ) T) ≠ 0 := by simp [hT]
  have : (ae (volume.restrict (Ioc (0 : ℝ) T))).NeBot := ae_restrict_neBot.2 hpos
  have hne : K.Nonempty := let ⟨t, ht⟩ := h.exists; ⟨_, ht⟩
  have hEq := Measure.eqOn_Icc_of_ae_eq volume hT.ne (f := fun t ↦ Metric.infDist (φ t) K)
    (g := fun _ ↦ 0) ?_ ((Metric.continuous_infDist_pt _).comp_continuousOn hφ) continuousOn_const
  · exact fun t ht ↦ (hK.mem_iff_infDist_zero hne).2 (hEq ht)
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [h] with t ht
  exact Metric.infDist_zero_of_mem ht

/-- An a.e. bound on `(0,T]` for the pointwise distance of two paths bounds their sup distance. -/
theorem dist_le_of_ae {T : ℝ} (hT : 0 < T) {g₁ g₂ : C(Icc (0 : ℝ) T, Y)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      dist (g₁ (projIcc 0 T hT.le t)) (g₂ (projIcc 0 T hT.le t)) ≤ c) :
    dist g₁ g₂ ≤ c := by
  refine (ContinuousMap.dist_le hc).2 fun x ↦ ?_
  have hφ : Continuous fun t ↦ dist (g₁ (projIcc 0 T hT.le t)) (g₂ (projIcc 0 T hT.le t)) := by
    have := continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le)
    exact (g₁.continuous.comp this).dist (g₂.continuous.comp this)
  have := mem_of_ae_mem hT hφ.continuousOn isClosed_Iic h x.val x.property
  simpa [projIcc_val] using this

/-! ### The strong-space-valued function represented by a path -/

variable {X : Type*} [Nonempty X]

/-- The `X`-valued function `t ↦ ι⁻¹(g(t))` represented by a path `g` with values in the range of
`ι` (extended constantly outside `[0,T]` by `projIcc`; an arbitrary value off the range). -/
def lift (ι : X → Y) {T : ℝ} (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, Y)) (t : ℝ) : X := by
  classical
  exact if h : g (projIcc 0 T hT t) ∈ range ι then h.choose else Classical.arbitrary X

/-- If `0 ≤ T` and `∀ t, g t ∈ range ι`, then `ι (lift ι hT g t)` equals `g (projIcc 0 T hT t)`.
-/
theorem lift_spec (ι : X → Y) {T : ℝ} (hT : 0 ≤ T) {g : C(Icc (0 : ℝ) T, Y)}
    (hg : ∀ t, g t ∈ range ι) (t : ℝ) :
    ι (lift ι hT g t) = g (projIcc 0 T hT t) := by
  rw [lift, dite_eq_left (hg _)]
  exact (hg _).choose_spec

/-- If the path stays in the image `ι '' B` and `ι` is injective, the lift stays in `B`. -/
theorem lift_mem (ι : X → Y) (hι : Function.Injective ι) {T : ℝ} (hT : 0 ≤ T) {B : Set X}
    {g : C(Icc (0 : ℝ) T, Y)} (hg : ∀ t, g t ∈ ι '' B) (t : ℝ) : lift ι hT g t ∈ B := by
  have hr : g (projIcc 0 T hT t) ∈ range ι := by
    obtain ⟨b, -, hb⟩ := hg (projIcc 0 T hT t); exact ⟨b, hb⟩
  obtain ⟨b, hb, hbe⟩ := hg (projIcc 0 T hT t)
  have : ι (lift ι hT g t) = ι b := by
    rw [hbe, lift, dite_eq_left hr]; exact hr.choose_spec
  rw [hι this]; exact hb

/-- An `X`-valued function whose image under `ι` is represented by the path a.e. equals the lift. -/
theorem ae_eq_lift (ι : X → Y) (hι : Function.Injective ι) {T : ℝ} (hT : 0 ≤ T)
    {g : C(Icc (0 : ℝ) T, Y)} (hg : ∀ t, g t ∈ range ι) {u : ℝ → X}
    (hu : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ι (u t) = g (projIcc 0 T hT t)) :
    u =ᵐ[volume.restrict (Ioc 0 T)] lift ι hT g := by
  filter_upwards [hu] with t ht
  exact hι (by rw [ht, lift_spec ι hT hg])

/-- **Measurability of the lift**: if continuous maps `P N : Y → X` recover every `x ∈ X` from
`ι x` in the limit (e.g. Fourier truncations or mollifications), the lift is strongly measurable. -/
theorem stronglyMeasurable_lift [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    (ι : X → Y) {T : ℝ} (hT : 0 ≤ T) {g : C(Icc (0 : ℝ) T, Y)} (hg : ∀ t, g t ∈ range ι)
    (P : ℕ → Y → X) (hP : ∀ N, Continuous (P N))
    (hPι : ∀ x, Tendsto (fun N ↦ P N (ι x)) atTop (𝓝 x)) :
    StronglyMeasurable (lift ι hT g) := by
  set G : ℝ → Y := fun t ↦ g (projIcc 0 T hT t) with hG
  have hGc : Continuous G := g.continuous.comp continuous_projIcc
  refine stronglyMeasurable_of_tendsto (f := fun (N : ℕ) t ↦ P N (G t)) atTop
    (fun N ↦ ((hP N).comp hGc).stronglyMeasurable) ?_
  refine tendsto_pi_nhds.2 fun t ↦ ?_
  have hx : G t = ι (lift ι hT g t) := (lift_spec ι hT hg t).symm
  simpa only [hx] using hPι (lift ι hT g t)

end Kato

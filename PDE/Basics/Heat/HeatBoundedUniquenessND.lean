import PDE.Basics.Heat.HeatKernelBoundedDataND
import PDE.Basics.Heat.HeatKernelGradientBoundND
import PDE.Basics.Heat.HeatMaximumPrincipleWholeSpace

/-!
# Bounded solutions of the heat equation on `ℝⁿ`

The `ℝⁿ` analogue of `HeatBoundedUniqueness1D`.

* `contDiffAt_x_heatConvolutionHKND_of_bounded`: for bounded measurable data `g` and `t > 0`,
  `x ↦ (K_α(·,t) ∗ g)(x)` is `C²` (the Hessian `∫ g(y) ∇²K(x−y,t) dy` is continuous in `x`
  by dominated convergence).
* `le_of_bounded_heat_solution_alpha`: the whole-space maximum principle
  (`HeatMaximumPrincipleWholeSpace.le_of_bounded_heat_solution`) for `u_t = α Δu`.
* `eq_on_Icc_of_bounded_heat_solution`: two bounded solutions of `u_t = α Δu` on `ℝⁿ × [0,T]`
  with the same initial data coincide on `ℝⁿ × [0,T]`.
* `IsBoundedHeatSolutionND α u`: bounded solution of `u_t = α Δu` on `ℝⁿ × (0,∞)`, continuous on
  `ℝⁿ × [0,∞)`; `IsBoundedHeatSolutionND.eq_of_initial` (uniqueness) and
  `IsBoundedHeatSolutionND.eq_heatConvolutionHKND` (representation by the heat kernel for bounded
  continuous initial data), together with `isBoundedHeatSolutionND_heatExtND`.
* `eq_heatConvolutionHKND_of_Icc`: the representation for a bounded solution given only on
  `ℝⁿ × [0,T]`.
* `IsBoundedHeatSolutionND.norm_gradient_le`: the gradient estimate
  `‖∇ₓu(x,t)‖ ≤ gradKernelL1Const n α · sup|g| / √t` for bounded solutions with bounded
  continuous initial data `g`.
-/

open MeasureTheory Filter Topology Set InnerProductSpace

namespace Heat

variable {n : ℕ} {α t B : ℝ} {g : E n → ℝ}

/-! ### Continuity of the Hessian integral and `C²` regularity in `x` -/

/-- `x ↦ ∫ g(y) ∇²K(x−y,t) dy` is continuous for bounded measurable `g`. -/
theorem continuous_integral_smul_HKhessianND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    Continuous (fun x : E n => ∫ y, g y • HKhessianND α (x - y) t) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨C, hC, hCb⟩ := norm_HKhessianND_le_gaussian (n := n) hα ht
  have hc : (0 : ℝ) < 8 * α * t := by positivity
  refine continuousAt_of_dominated
    (bound := fun y : E n => (B * C * Real.exp (1 / (8 * α * t))) *
      Real.exp (-‖x - y‖ ^ 2 / (2 * (8 * α * t)))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x' => hg.smul cont_HKhessianND.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with x' hx'
    exact Eventually.of_forall fun y =>
      norm_smul_gaussianKernel_le_of_mem_ball hc hC hCb hB x y x' hx'
  · exact (integrable_exp_neg_norm_sq_div (by positivity) x).const_mul _
  · refine Eventually.of_forall fun y => ?_
    have hc0 : Continuous (fun x' : E n => HKhessianND α (x' - y) t) :=
      (continuous_HKhessianND (α := α) (t := t)).comp (continuous_id.sub continuous_const)
    have hc' : Continuous (fun x' : E n => g y • HKhessianND α (x' - y) t) := hc0.const_smul (g y)
    exact hc'.continuousAt

/-- `x ↦ ∫ g(y) ∇K(x−y,t) dy` is `C¹` for bounded measurable `g`. -/
theorem contDiffAt_integral_smul_HKgradND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    ContDiffAt ℝ 1 (fun x' => ∫ y, g y • HKgradND α (x' - y) t) x := by
  rw [contDiffAt_one_iff]
  refine ⟨fun x' => ∫ y, g y • HKhessianND α (x' - y) t, univ, univ_mem, ?_, fun x' _ => ?_⟩
  · exact (continuous_integral_smul_HKhessianND_of_bounded hα ht hg hB).continuousOn
  · exact hasFDerivAt_gradient_heatConvolutionHKND_of_bounded hα ht hg hB x'

/-- **`C²` regularity in `x`** of `K_α(·,t) ∗ g` for bounded measurable `g`, `t > 0`. -/
theorem contDiffAt_x_heatConvolutionHKND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    ContDiffAt ℝ 2 (fun x' => heatConvolutionHKND α g x' t) x := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun x' => (toDual ℝ (E n)) (∫ y, g y • HKgradND α (x' - y) t), ⟨univ, univ_mem,
    fun x' _ => ?_⟩, ?_⟩
  · have h := hasFDerivAt_x_heatConvolutionHKND_of_bounded hα ht hg hB x'
    have h_eq : (∫ y, g y • (toDual ℝ (E n)) (HKgradND α (x' - y) t)) =
        (toDual ℝ (E n)) (∫ y, g y • HKgradND α (x' - y) t) := by
      have h1 : (fun y => g y • (toDual ℝ (E n)) (HKgradND α (x' - y) t)) =
          fun y => toDual ℝ (E n) (g y • HKgradND α (x' - y) t) := by
        funext y; exact (map_smul (toDual ℝ (E n)) (g y) (HKgradND α (x' - y) t)).symm
      rw [h1]
      exact (toDual ℝ (E n)).toLinearIsometry.integral_comp_comm _
    rw [h_eq] at h
    exact h
  · exact (toDual ℝ (E n)).contDiff.contDiffAt.comp x
      (contDiffAt_integral_smul_HKgradND_of_bounded hα ht hg hB x)

/-! ### The whole-space maximum principle for `u_t = α Δu` -/

/-- Whole-space maximum principle for bounded solutions of `u_t = α Δu` on `ℝⁿ × (0,T)`. -/
theorem le_of_bounded_heat_solution_alpha (hn : 0 < n) (hα : 0 < α) {T : ℝ} (hT : 0 < T)
    {u : E n → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hbdd : ∃ B : ℝ, ∀ x t, t ∈ Icc 0 T → |u x t| ≤ B)
    (hspace : ∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (u x) (α * laplacian (fun y => u y t) x) t)
    {M : ℝ} (hM : ∀ y, u y 0 ≤ M) : ∀ x, ∀ t ∈ Icc 0 T, u x t ≤ M := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hdiv_mem_Icc : ∀ τ, τ ∈ Icc 0 (α * T) → τ / α ∈ Icc 0 T :=
    fun τ hτ => ⟨div_nonneg hτ.1 hα.le, (div_le_iff₀' hα).mpr hτ.2⟩
  have hdiv_mem_Ioo : ∀ τ, τ ∈ Ioo 0 (α * T) → τ / α ∈ Ioo 0 T :=
    fun τ hτ => ⟨div_pos hτ.1 hα, (div_lt_iff₀' hα).mpr hτ.2⟩
  have hmain := le_of_bounded_heat_solution hn (mul_pos hα hT)
    (u := fun p τ => u p (τ / α))
    (hcont := by
      show ContinuousOn ((fun p : E n × ℝ => u p.1 p.2) ∘
        (fun p : E n × ℝ => (p.1, p.2 / α))) (univ ×ˢ Icc 0 (α * T))
      exact hcont.comp (continuous_fst.prodMk (continuous_snd.div_const α)).continuousOn
        (fun ⟨_, τ⟩ ⟨_, hτ⟩ => ⟨trivial, hdiv_mem_Icc τ hτ⟩))
    (hbdd := by
      obtain ⟨B, hB⟩ := hbdd
      exact ⟨B, fun p τ hτ => hB p (τ / α) (hdiv_mem_Icc τ hτ)⟩)
    (hspace := fun p τ hτ => hspace p (τ / α) (hdiv_mem_Ioo τ hτ))
    (htime := fun p τ hτ => by
      have h_mem := hdiv_mem_Ioo τ hτ
      have hda := (htime p (τ / α) h_mem).comp τ ((hasDerivAt_id τ).div_const α)
      have hval : (α * laplacian (fun y => u y (τ / α)) p) * (1 / α) =
          laplacian (fun y => u y (τ / α)) p := by
        field_simp
      rw [hval] at hda
      exact hda)
    (hM := fun p => by show u p (0 / α) ≤ M; simp [hM])
  intro x t ht
  have := hmain x (α * t) ⟨mul_nonneg hα.le ht.1, mul_le_mul_of_nonneg_left ht.2 hα.le⟩
  simp only [mul_div_cancel_left₀ t hα_ne] at this
  exact this

/-- `Δ(f − g) = Δf − Δg` at points of `C²` regularity. -/
lemma laplacian_sub_of_contDiffAt_slice {f g : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y => f y - g y) x = laplacian f x - laplacian g x := by
  have h : (fun y => f y - g y) = fun y => f y + (-g y) := funext fun y => sub_eq_add_neg _ _
  rw [h, laplacian_add n f (fun y => -g y) x hf hg.neg, laplacian_neg n g x, sub_eq_add_neg]

/-- **Uniqueness on a time slab**: two bounded solutions of `u_t = α Δu` on `ℝⁿ × (0,T)`,
continuous and bounded on `ℝⁿ × [0,T]`, with the same initial data coincide on `ℝⁿ × [0,T]`. -/
theorem eq_on_Icc_of_bounded_heat_solution (hn : 0 < n) (hα : 0 < α) {T : ℝ} (hT : 0 < T)
    {u v : E n → ℝ → ℝ}
    (hucont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hubdd : ∃ B : ℝ, ∀ x t, t ∈ Icc 0 T → |u x t| ≤ B)
    (huspace : ∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (hutime : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (u x) (α * laplacian (fun y => u y t) x) t)
    (hvcont : ContinuousOn (fun p : E n × ℝ => v p.1 p.2) (univ ×ˢ Icc 0 T))
    (hvbdd : ∃ B : ℝ, ∀ x t, t ∈ Icc 0 T → |v x t| ≤ B)
    (hvspace : ∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => v y t) x)
    (hvtime : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (v x) (α * laplacian (fun y => v y t) x) t)
    (h0 : ∀ x, u x 0 = v x 0) : ∀ x, ∀ t ∈ Icc 0 T, u x t = v x t := by
  -- one-sided comparison, applied twice
  have key : ∀ (a b : E n → ℝ → ℝ),
      ContinuousOn (fun p : E n × ℝ => a p.1 p.2) (univ ×ˢ Icc 0 T) →
      (∃ B : ℝ, ∀ x t, t ∈ Icc 0 T → |a x t| ≤ B) →
      (∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => a y t) x) →
      (∀ x t, t ∈ Ioo 0 T → HasDerivAt (a x) (α * laplacian (fun y => a y t) x) t) →
      ContinuousOn (fun p : E n × ℝ => b p.1 p.2) (univ ×ˢ Icc 0 T) →
      (∃ B : ℝ, ∀ x t, t ∈ Icc 0 T → |b x t| ≤ B) →
      (∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => b y t) x) →
      (∀ x t, t ∈ Ioo 0 T → HasDerivAt (b x) (α * laplacian (fun y => b y t) x) t) →
      (∀ x, a x 0 = b x 0) → ∀ x, ∀ t ∈ Icc 0 T, a x t ≤ b x t := by
    intro a b hacont habdd haspace hatime hbcont hbbdd hbspace hbtime hab x t ht
    have hw := le_of_bounded_heat_solution_alpha hn hα hT
      (u := fun x t => a x t - b x t)
      (hcont := hacont.sub hbcont)
      (hbdd := by
        obtain ⟨Ba, hBa⟩ := habdd; obtain ⟨Bb, hBb⟩ := hbbdd
        exact ⟨Ba + Bb, fun x t ht => by
          have h1 := hBa x t ht; have h2 := hBb x t ht
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith⟩)
      (hspace := fun x t ht => (haspace x t ht).sub (hbspace x t ht))
      (htime := fun x t ht => by
        rw [laplacian_sub_of_contDiffAt_slice (haspace x t ht) (hbspace x t ht), mul_sub]
        exact (hatime x t ht).sub (hbtime x t ht))
      (hM := fun y => by show a y 0 - b y 0 ≤ 0; rw [hab y]; simp)
      x t ht
    linarith
  intro x t ht
  exact le_antisymm
    (key u v hucont hubdd huspace hutime hvcont hvbdd hvspace hvtime h0 x t ht)
    (key v u hvcont hvbdd hvspace hvtime hucont hubdd huspace hutime
      (fun y => (h0 y).symm) x t ht)

/-! ### Bounded solutions on `ℝⁿ × (0,∞)` -/

/-- A **bounded solution** of `u_t = α Δu` on `ℝⁿ × (0,∞)`: continuous on `ℝⁿ × [0,∞)`, bounded,
`C²` in space and differentiable in time with `u_t = α Δu` for `t > 0`. -/
structure IsBoundedHeatSolutionND (α : ℝ) (u : E n → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (univ ×ˢ Ici 0)
  bdd : ∃ B : ℝ, ∀ x t, 0 ≤ t → |u x t| ≤ B
  space : ∀ x t, 0 < t → ContDiffAt ℝ 2 (fun y => u y t) x
  time : ∀ x t, 0 < t → HasDerivAt (u x) (α * laplacian (fun y => u y t) x) t

/-- **Uniqueness** of bounded solutions with the same initial data. -/
theorem IsBoundedHeatSolutionND.eq_of_initial (hn : 0 < n) (hα : 0 < α) {u v : E n → ℝ → ℝ}
    (hu : IsBoundedHeatSolutionND α u) (hv : IsBoundedHeatSolutionND α v)
    (h0 : ∀ x, u x 0 = v x 0) : ∀ x t, 0 ≤ t → u x t = v x t := by
  intro x t ht
  have hT : (0 : ℝ) < t + 1 := by linarith
  refine eq_on_Icc_of_bounded_heat_solution hn hα hT
    (hu.cont.mono (prod_mono_right Icc_subset_Ici_self))
    (by obtain ⟨B, hB⟩ := hu.bdd; exact ⟨B, fun x t ht => hB x t ht.1⟩)
    (fun x t ht => hu.space x t ht.1) (fun x t ht => hu.time x t ht.1)
    (hv.cont.mono (prod_mono_right Icc_subset_Ici_self))
    (by obtain ⟨B, hB⟩ := hv.bdd; exact ⟨B, fun x t ht => hB x t ht.1⟩)
    (fun x t ht => hv.space x t ht.1) (fun x t ht => hv.time x t ht.1)
    h0 x t ⟨ht, by linarith⟩

/-- `heatExtND α g` is a bounded solution for bounded continuous `g`. -/
theorem isBoundedHeatSolutionND_heatExtND (hn : 0 < n) (hα : 0 < α) (hg : Continuous g)
    (hB : ∀ y, |g y| ≤ B) : IsBoundedHeatSolutionND α (heatExtND α g) where
  cont := continuousOn_heatExtND hn hα hg hB
  bdd := ⟨B, fun x t ht => by
    unfold heatExtND
    split_ifs with h
    · exact abs_heatConvolutionHKND_le_of_bounded hα h hg.aestronglyMeasurable hB x
    · exact hB x⟩
  space := fun x t ht => by
    rw [show (fun y => heatExtND α g y t) = fun y => heatConvolutionHKND α g y t from
      funext (heatExtND_of_pos ht)]
    exact contDiffAt_x_heatConvolutionHKND_of_bounded hα ht hg.aestronglyMeasurable hB x
  time := fun x t ht => by
    have hm : AEStronglyMeasurable g volume := hg.aestronglyMeasurable
    have heq : (fun y' => heatExtND α g y' t) = fun y' => heatConvolutionHKND α g y' t :=
      funext (heatExtND_of_pos ht)
    rw [heq]
    exact (hasDerivAt_t_heatConvolutionHKND_eq_laplacian hα ht hm hB x).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht) fun τ hτ => heatExtND_of_pos hτ x)

/-- **Representation**: a bounded solution with bounded continuous initial data `g` is
`K_α ∗ g` for `t > 0`. -/
theorem IsBoundedHeatSolutionND.eq_heatConvolutionHKND (hn : 0 < n) (hα : 0 < α)
    {u : E n → ℝ → ℝ} (hu : IsBoundedHeatSolutionND α u) (hg : Continuous g)
    (hB : ∀ y, |g y| ≤ B) (h0 : ∀ x, u x 0 = g x) :
    ∀ x t, 0 < t → u x t = heatConvolutionHKND α g x t := by
  intro x t ht
  have := hu.eq_of_initial hn hα (isBoundedHeatSolutionND_heatExtND hn hα hg hB)
    (fun x => by rw [h0, heatExtND_zero]) x t ht.le
  rw [this, heatExtND_of_pos ht]

/-- **Representation on a time slab**: a bounded solution of `u_t = α Δu` on `ℝⁿ × (0,T)`,
continuous and bounded on `ℝⁿ × [0,T]`, with bounded continuous initial data `g`, equals
`K_α ∗ g` on `ℝⁿ × (0,T]`. -/
theorem eq_heatConvolutionHKND_of_Icc (hn : 0 < n) (hα : 0 < α) {T : ℝ} (hT : 0 < T)
    {u : E n → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : E n × ℝ => u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hbdd : ∃ B : ℝ, ∀ x t, t ∈ Icc 0 T → |u x t| ≤ B)
    (hspace : ∀ x t, t ∈ Ioo 0 T → ContDiffAt ℝ 2 (fun y => u y t) x)
    (htime : ∀ x t, t ∈ Ioo 0 T → HasDerivAt (u x) (α * laplacian (fun y => u y t) x) t)
    (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) (h0 : ∀ x, u x 0 = g x) :
    ∀ x, ∀ t ∈ Ioc 0 T, u x t = heatConvolutionHKND α g x t := by
  intro x t ht
  have hv := isBoundedHeatSolutionND_heatExtND hn hα hg hB
  have := eq_on_Icc_of_bounded_heat_solution hn hα hT hcont hbdd hspace htime
    (hv.cont.mono (prod_mono_right Icc_subset_Ici_self))
    (by obtain ⟨B, hB⟩ := hv.bdd; exact ⟨B, fun x t ht => hB x t ht.1⟩)
    (fun x t ht => hv.space x t ht.1) (fun x t ht => hv.time x t ht.1)
    (fun x => by rw [h0, heatExtND_zero]) x t ⟨ht.1.le, ht.2⟩
  rw [this, heatExtND_of_pos ht.1]

/-- **Gradient estimate for bounded solutions**: if `u` is a bounded solution of `u_t = α Δu` with
bounded continuous initial data `g`, `|g| ≤ B`, then for `t > 0`
`‖∇ₓu(x,t)‖ ≤ gradKernelL1Const n α · B / √t` (via the representation `u = K_α ∗ g` and
`norm_gradient_heatConvolutionHKND_le`). -/
theorem IsBoundedHeatSolutionND.norm_gradient_le (hn : 0 < n) (hα : 0 < α)
    {u : E n → ℝ → ℝ} (hu : IsBoundedHeatSolutionND α u) (hg : Continuous g)
    (hB : ∀ y, |g y| ≤ B) (h0 : ∀ x, u x 0 = g x) (x : E n) (ht : 0 < t) :
    ‖gradient (fun y => u y t) x‖ ≤ gradKernelL1Const n α * B / Real.sqrt t := by
  have hslice : (fun y => u y t) = fun y => heatConvolutionHKND α g y t :=
    funext fun y => hu.eq_heatConvolutionHKND hn hα hg hB h0 y t ht
  rw [hslice]
  exact norm_gradient_heatConvolutionHKND_le hn hα ht hg.aestronglyMeasurable hB x

end Heat

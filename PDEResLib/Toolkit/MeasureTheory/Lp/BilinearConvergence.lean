import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# Convergence of products in `Lᵖ`

Let `B` be a bounded bilinear map between normed spaces.

## Main results

* `ContinuousLinearMap.eLpNorm_bilin_le`: Hölder's inequality
  `‖B(f, g)‖_r ≤ ‖B‖ ‖f‖_p ‖g‖_q`, `1/p + 1/q = 1/r`.
* `ContinuousLinearMap.tendsto_eLpNorm_bilin_sub`: if `uᵢ → f` in `Lᵖ` and `vᵢ → g` in `L^q`, then
  `B(uᵢ, vᵢ) → B(f, g)` in `Lʳ`; `ContinuousLinearMap.tendsto_eLpNorm_bilin_sub_left` is the case of
  a fixed second factor.
* `ContinuousLinearMap.tendsto_eLpNorm_bilin_sub_of_ae_tendsto`: if `uᵢ → f` almost everywhere with
  `‖uᵢ‖ ≤ C` and `vᵢ → g` in `Lᵖ`, `p < ∞`, then `B(uᵢ, vᵢ) → B(f, g)` in `Lᵖ`.
-/

open MeasureTheory Filter PDEResLib
open scoped ENNReal Topology

variable {α ι E F G : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {p q r : ℝ≥0∞}

/-- **Hölder's inequality for a bounded bilinear map**. -/
theorem ContinuousLinearMap.eLpNorm_bilin_le [p.HolderTriple q r] (B : E →L[ℝ] F →L[ℝ] G)
    {f : α → E} {g : α → F} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ B (f x) (g x)) r μ ≤ ‖B‖ₑ * eLpNorm f p μ * eLpNorm g q μ :=
  eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ B a b) _
    (fun _ _ ↦ B.aestronglyMeasurable_comp₂ hf hg) hf hg (ae_of_all _ fun _ ↦ B.le_opENorm₂ _ _)

/-- If `uᵢ → f` in `Lᵖ` and `g ∈ L^q`, `1/p + 1/q = 1/r`, then `B(uᵢ, g) → B(f, g)` in `Lʳ` for
every bounded bilinear map `B`. -/
theorem ContinuousLinearMap.tendsto_eLpNorm_bilin_sub_left [p.HolderTriple q r]
    (B : E →L[ℝ] F →L[ℝ] G) {u : ι → α → E} {f : α → E} {g : α → F} (hg : MemLp g q μ)
    (hf : AEStronglyMeasurable f μ) (hu : ∀ i, AEStronglyMeasurable (u i) μ)
    (huf : Tendsto (fun i ↦ eLpNorm (fun x ↦ u i x - f x) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ B (u i x) (g x) - B (f x) (g x)) r μ) l (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (b := eLpNorm g q μ)
    (ENNReal.Tendsto.const_mul (a := ‖B‖ₑ) huf (.inr eNorm_ne_top)) (.inr hg.eLpNorm_ne_top)
  rw [mul_zero, zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun i ↦ ?_
  simp only [← sub_apply, ← map_sub]
  exact B.eLpNorm_bilin_le ((hu i).sub hf) hg.aestronglyMeasurable

/-- **Products converge**: if `fᵢ → f` in `Lᵖ` and `gᵢ → g` in `L^q`, `1/p + 1/q = 1/r`, then
`B(fᵢ, gᵢ) → B(f, g)` in `Lʳ` for every bounded bilinear map `B`. -/
theorem ContinuousLinearMap.tendsto_eLpNorm_bilin_sub [p.HolderTriple q r] (hr : 1 ≤ r)
    (B : E →L[ℝ] F →L[ℝ] G) {u : ι → α → E} {v : ι → α → F} {f : α → E} {g : α → F}
    (hf : MemLp f p μ) (hg : MemLp g q μ) (hu : ∀ᶠ i in l, AEStronglyMeasurable (u i) μ)
    (hv : ∀ᶠ i in l, AEStronglyMeasurable (v i) μ)
    (huf : Tendsto (fun i ↦ eLpNorm (fun x ↦ u i x - f x) p μ) l (𝓝 0))
    (hvg : Tendsto (fun i ↦ eLpNorm (fun x ↦ v i x - g x) q μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ B (u i x) (v i x) - B (f x) (g x)) r μ) l (𝓝 0) := by
  have h1 := ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul (a := ‖B‖ₑ) huf (.inr eNorm_ne_top))
    (.inr ENNReal.zero_ne_top) hvg (.inr (by simp))
  have h2 := ENNReal.Tendsto.mul_const (b := eLpNorm g q μ)
    (ENNReal.Tendsto.const_mul (a := ‖B‖ₑ) huf (.inr eNorm_ne_top)) (.inr hg.eLpNorm_ne_top)
  have h3 := ENNReal.Tendsto.const_mul (a := ‖B‖ₑ * eLpNorm f p μ) hvg
    (.inr (ENNReal.mul_ne_top eNorm_ne_top hf.eLpNorm_ne_top))
  have h := (h1.add h2).add h3
  simp only [mul_zero, zero_mul, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hu, hv] with i hu hv
  have hd := hu.sub hf.aestronglyMeasurable
  have he := hv.sub hg.aestronglyMeasurable
  have e : (fun x ↦ B (u i x) (v i x) - B (f x) (g x)) = (fun x ↦ B (u i x - f x) (v i x - g x)) +
      (fun x ↦ B (u i x - f x) (g x)) + fun x ↦ B (f x) (v i x - g x) := by
    ext x; simp; abel
  rw [e]
  exact (eLpNorm_add_le hr).trans (add_le_add ((eLpNorm_add_le hr).trans
    (add_le_add (B.eLpNorm_bilin_le hd he) (B.eLpNorm_bilin_le hd hg.aestronglyMeasurable)))
      (B.eLpNorm_bilin_le hf.aestronglyMeasurable he))

/-- If `uᵢ → f` almost everywhere with `‖uᵢ‖ ≤ C`, and `vᵢ → g` in `Lᵖ`, `1 ≤ p < ∞`, then
`B(uᵢ, vᵢ) → B(f, g)` in `Lᵖ` for every bounded bilinear map `B`. -/
theorem ContinuousLinearMap.tendsto_eLpNorm_bilin_sub_of_ae_tendsto [l.IsCountablyGenerated]
    [l.NeBot] (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (B : E →L[ℝ] F →L[ℝ] G) {u : ι → α → E} {v : ι → α → F} {f : α → E} {g : α → F} {C : ℝ}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hv : ∀ i, AEStronglyMeasurable (v i) μ)
    (hg : MemLp g p μ) (hC : ∀ i x, ‖u i x‖ ≤ C)
    (huf : ∀ᵐ x ∂μ, Tendsto (fun i ↦ u i x) l (𝓝 (f x)))
    (hvg : Tendsto (fun i ↦ eLpNorm (fun x ↦ v i x - g x) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ B (u i x) (v i x) - B (f x) (g x)) p μ) l (𝓝 0) := by
  have hf := aestronglyMeasurable_of_tendsto_ae l hu huf
  have hB (a : E) (b : F) (h : ‖a‖ ≤ C) : ‖B a b‖ ≤ ‖B‖ * C * ‖b‖ :=
    (B.le_opNorm₂ a b).trans (by gcongr)
  have hY : Tendsto (fun i ↦ eLpNorm (fun x ↦ B (u i x) (g x) - B (f x) (g x)) p μ) l (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated (g := fun x ↦ 2 * (‖B‖ * C) * ‖g x‖) hp'
      (fun i ↦ (B.aestronglyMeasurable_comp₂ (hu i) hg.aestronglyMeasurable).sub
        (B.aestronglyMeasurable_comp₂ hf hg.aestronglyMeasurable)) (hg.norm.const_mul _)
      (fun i ↦ huf.mono fun x hx ↦ ?_) (huf.mono fun x hx ↦ ?_)
    · refine (norm_sub_le _ _).trans ((add_le_add (hB _ (g x) (hC i x)) (hB _ (g x)
        (le_of_tendsto hx.norm (.of_forall fun i ↦ hC i x)))).trans_eq (by ring))
    · simpa using (((B.flip (g x)).continuous.tendsto (f x)).comp hx).sub_const (B (f x) (g x))
  have hlim := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (‖B‖ * C)) hvg
    (.inr ENNReal.ofReal_ne_top)).add hY
  rw [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  have e : (fun x ↦ B (u i x) (v i x) - B (f x) (g x)) =
      (fun x ↦ B (u i x) (v i x - g x)) + fun x ↦ B (u i x) (g x) - B (f x) (g x) := by
    ext x; simp
  rw [e]
  refine (eLpNorm_add_le hp).trans (add_le_add_left ?_ _)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (B.aestronglyMeasurable_comp₂ (hu i) ((hv i).sub hg.aestronglyMeasurable))
    (ae_of_all _ fun x ↦ hB _ _ (hC i x)) p

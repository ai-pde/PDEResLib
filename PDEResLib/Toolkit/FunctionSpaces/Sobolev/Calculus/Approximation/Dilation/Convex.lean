import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Smoothing
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# Dilations of Sobolev functions on convex sets

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `c ∈ E` and `0 < a ≤ 1`. The homothety `x ↦ c + a • (x - c)` contracts towards `c`.
This file bounds the change of a Sobolev function under such a dilation, without an extension
operator: if `Ω` is open, convex, contains `c` and
lies in `closedBall c R`, then every `f ∈ W^{1,p}(Ω; F)` satisfies, for `1 ≤ p < ∞`,
`‖f - f (c + a • (· - c))‖_{Lᵖ(Ω)} ≤ R (1 - a) a^{-n/p} ‖Df‖_{Lᵖ(Ω)}`, `n = dim E`.

## Main results

* `PDEResLib.eLpNorm_sub_comp_homothety_le_of_contDiffOn`: the estimate for `C¹` functions on an
  open set `A` which is star-shaped with respect to `c` along `[a, 1]`.
* `PDEResLib.MemWkp.eLpNorm_sub_comp_homothety_le_of_subset`: the estimate for
  `f ∈ W^{1,p}(Ω; F)` on an open star-shaped piece `A` of a compact subset of `Ω`.
* `PDEResLib.MemWkp.eLpNorm_sub_comp_homothety_le`: **the dilation estimate** for
  `f ∈ W^{1,p}(Ω; F)` on a convex open set `Ω ∋ c` contained in `closedBall c R`.

## Implementation notes

* For smooth `ψ` this is the segment estimate `PDEResLib.eLpNorm_sub_le_of_segments` with the
  change of variables under the homotheties `x ↦ c + s (x - c)`, `a ≤ s ≤ 1`
  (`PDEResLib.lintegral_comp_homothety`, in
  `Sobolev/Calculus/ChangeOfVariables/Linear.lean`).
* No smooth approximation of `f` up to `∂Ω` is available (Meyers–Serrin is not used). Instead
  `Ω` is exhausted by the sets `A_s = c + s (Ω - c)`, `s ↑ 1`, whose closures are compact subsets of
  `Ω` by convexity; on `A_s` the mollifications of `f` converge in `W^{1,p}`, and the estimate on
  `Ω` follows by monotone convergence (`PDEResLib.eLpNorm_restrict_iUnion_le`,
  `Sobolev/Basic/Lp.lean`).
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace Module
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The dilation estimate for `C¹` functions -/

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Dilation estimate for `C¹` functions**: let `A` be open, `‖x - c‖ ≤ R` on `A`, `0 < a ≤ 1`,
and `A` star-shaped with respect to `c` along `[a, 1]` (`c + t (x - c) ∈ A` for `x ∈ A`,
`a ≤ t ≤ 1`). For `ψ ∈ C¹(A; F)` and `1 ≤ p < ∞`,
`‖ψ - ψ (c + a • (· - c))‖_{Lᵖ(A)} ≤ R (1 - a) (a⁻ⁿ)^{1/p} ‖Dψ‖_{Lᵖ(A)}`, `n = dim E`. -/
theorem eLpNorm_sub_comp_homothety_le_of_contDiffOn {A : Set E} (hA : IsOpen A) (c : E) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hstar : ∀ x ∈ A, ∀ t ∈ Icc a 1, c + t • (x - c) ∈ A) {R : ℝ}
    (hR : ∀ x ∈ A, ‖x - c‖ ≤ R) {ψ : E → F} (hψ : ContDiffOn ℝ 1 ψ A) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    eLpNorm (fun x ↦ ψ x - ψ (c + a • (x - c))) p (μ.restrict A) ≤
      ENNReal.ofReal (R * (1 - a)) * ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ ^ (1 / p.toReal) *
        eLpNorm (fderiv ℝ ψ) p (μ.restrict A) := by
  have hAm := hA.measurableSet
  have hpath (x : E) (s : ℝ) : x - s • ((1 - a) • (x - c)) = c + (1 - s * (1 - a)) • (x - c) := by
    module
  have hend (x : E) : c + a • (x - c) = x - (1 - a) • (x - c) := by module
  have hσ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 1 - s * (1 - a) ∈ Icc a 1 := by
    constructor <;> nlinarith [hs.1, hs.2]
  have hf : AEStronglyMeasurable (fun x ↦ ψ (c + a • (x - c)) - ψ x) (μ.restrict A) :=
    ((hψ.continuousOn.comp (by fun_prop)
      fun x hx ↦ hstar x hx a ⟨le_rfl, ha1⟩).sub hψ.continuousOn).aestronglyMeasurable hAm
  rw [show (fun x ↦ ψ x - ψ (c + a • (x - c))) = -fun x ↦ ψ (c + a • (x - c)) - ψ x by
    ext x; simp, eLpNorm_neg]
  simp only [hend] at hf ⊢
  refine eLpNorm_sub_le_of_segments (b := fun x ↦ x) hA hψ hAm subset_rfl measurable_id
    (by fun_prop) hf (ae_restrict_of_forall_mem hAm fun x hx ↦ ?_)
    (ae_restrict_of_forall_mem hAm fun x hx s hs ↦ hpath x s ▸ hstar x hx _ (hσ hs))
    (fun s hs P _ ↦ (setLIntegral_le_lintegral _ _).trans ?_) hp1 hp
  · rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hR x hx])
  · have hs0 := ha0.trans_le (hσ hs).1
    simp_rw [hpath]
    rw [lintegral_comp_homothety c hs0.ne' P, abs_of_pos (pow_pos hs0 _)]
    gcongr
    exact (hσ hs).1

end Smooth

/-! ### The dilation estimate for Sobolev functions -/

section Sobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {f : E → F}

/-- **Dilation estimate on a compactly contained piece**: let `f ∈ W^{1,p}(Ω; F)`,
`1 ≤ p < ∞`, and let `A ⊆ K ⊆ Ω` with `A` open, `K` compact, `‖x - c‖ ≤ R` on `A`, and `A`
star-shaped with respect to `c` along `[a, 1]`, `0 < a ≤ 1`. Then
`‖f - f (c + a • (· - c))‖_{Lᵖ(A)} ≤ R (1 - a) (a⁻ⁿ)^{1/p} ‖Df‖_{Lᵖ(Ω)}`. -/
theorem MemWkp.eLpNorm_sub_comp_homothety_le_of_subset (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {A K : Set E} (hA : IsOpen A) (hK : IsCompact K) (hAK : A ⊆ K)
    (hKΩ : K ⊆ Ω) (c : E) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hstar : ∀ x ∈ A, ∀ t ∈ Icc a 1, c + t • (x - c) ∈ A) {R : ℝ}
    (hR : ∀ x ∈ A, ‖x - c‖ ≤ R) :
    eLpNorm (fun x ↦ f x - f (c + a • (x - c))) p (μ.restrict A) ≤
      ENNReal.ofReal (R * (1 - a)) * ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ ^ (1 / p.toReal) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  have hr (x : ℝ) : ENNReal.ofReal x ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hswap (g : E → F) : eLpNorm (fun x ↦ g x - g (c + a • (x - c))) p (μ.restrict A) =
      eLpNorm (fun x ↦ g (c + a • (x - c)) - g x) p (μ.restrict A) := eLpNorm_sub_comm _ _ _ _
  rw [hswap, ← eLpNorm_weakFDeriv]
  exact hf.eLpNorm_comp_sub_le_of_contDiffOn hp1 hp hA hK hAK hKΩ hAK
    (T := fun x ↦ c + a • (x - c)) (hr _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hr _))
    (fun g hg ↦ eLpNorm_comp_homothety_le c ha0.ne' (zero_lt_one.trans_le hp1).ne' hp
      hA.measurableSet hK.measurableSet (fun x hx ↦ hAK (hstar x hx a ⟨le_rfl, ha1⟩)) hg)
    fun ψ hψ ↦ hswap ψ ▸ eLpNorm_sub_comp_homothety_le_of_contDiffOn hA c ha0 ha1 hstar hR hψ hp1 hp

/-- **Dilation estimate on convex sets**: let `Ω` be open and convex, `c ∈ Ω`, `‖x - c‖ ≤ R` on `Ω`
and `0 < a ≤ 1`. Every `f ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`, satisfies
`‖f - f (c + a • (· - c))‖_{Lᵖ(Ω)} ≤ R (1 - a) (a⁻ⁿ)^{1/p} ‖Df‖_{Lᵖ(Ω)}`, `n = dim E`. -/
theorem MemWkp.eLpNorm_sub_comp_homothety_le (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (hΩc : Convex ℝ (Ω : Set E)) {c : E} (hc : c ∈ Ω) {R : ℝ}
    (hR : ∀ x ∈ Ω, ‖x - c‖ ≤ R) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    eLpNorm (fun x ↦ f x - f (c + a • (x - c))) p (μ.restrict Ω) ≤
      ENNReal.ofReal (R * (1 - a)) * ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ ^ (1 / p.toReal) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hΩb : Bornology.IsBounded (Ω : Set E) :=
    isBounded_closedBall.subset fun x hx ↦ by simpa [dist_eq_norm] using hR x hx
  have hcint : c ∈ interior (Ω : Set E) := by rwa [Ω.isOpen.interior_eq]
  -- the exhaustion `A k = c + s k (Ω - c)`, `s k = 1 - 1 / (k + 2) ↑ 1`
  set s : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2) with hs_def
  have hs0 : ∀ k, 0 < s k := fun k ↦ by
    have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    simp only [s]; linarith
  have hs1 : ∀ k, s k < 1 := fun k ↦ by
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    simp only [s]
    linarith
  have hsmono : Monotone s := fun k l hkl ↦ by
    simp only [s]
    gcongr
  set A : ℕ → Set E := fun k ↦ (fun x ↦ c + (s k)⁻¹ • (x - c)) ⁻¹' Ω with hA_def
  have hAcont : ∀ k, Continuous fun x : E ↦ c + (s k)⁻¹ • (x - c) := fun k ↦
    continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))
  have hAo : ∀ k, IsOpen (A k) := fun k ↦ Ω.isOpen.preimage (hAcont k)
  -- the point `x ∈ A k` is `c + s k (y - c)` with `y ∈ Ω`
  have hxy : ∀ k x, x = c + s k • ((c + (s k)⁻¹ • (x - c)) - c) := fun k x ↦ by
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (hs0 k).ne', one_smul,
      add_sub_cancel]
  have hseg : ∀ y ∈ (Ω : Set E), ∀ t ∈ Icc (0 : ℝ) 1, c + t • (y - c) ∈ (Ω : Set E) :=
    fun y hy t ht ↦ hΩc.add_smul_sub_mem hc hy ht
  have hAΩ : ∀ k, A k ⊆ Ω := fun k x hx ↦ by
    rw [hxy k x]
    exact hseg _ hx (s k) ⟨(hs0 k).le, (hs1 k).le⟩
  have hstar : ∀ k, ∀ x ∈ A k, ∀ t ∈ Icc a 1, c + t • (x - c) ∈ A k := by
    intro k x hx t ht
    change c + (s k)⁻¹ • ((c + t • (x - c)) - c) ∈ (Ω : Set E)
    rw [add_sub_cancel_left, smul_comm, ← add_sub_cancel_left c ((s k)⁻¹ • (x - c))]
    exact hseg _ hx t ⟨ha0.le.trans ht.1, ht.2⟩
  have hAmono : Monotone A := by
    intro k l hkl x hx
    change c + (s l)⁻¹ • (x - c) ∈ (Ω : Set E)
    have h : c + (s l)⁻¹ • (x - c) =
        c + (s k / s l) • ((c + (s k)⁻¹ • (x - c)) - c) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (hs0 k).ne',
        one_div]
    rw [h]
    exact hseg _ hx _ ⟨(div_pos (hs0 k) (hs0 l)).le, (div_le_one (hs0 l)).2 (hsmono hkl)⟩
  have hAU : (⋃ k, A k) = Ω := by
    refine Subset.antisymm (iUnion_subset hAΩ) fun x hx ↦ ?_
    have hlim : Tendsto (fun k ↦ c + (s k)⁻¹ • (x - c)) atTop (𝓝 (c + (1 : ℝ)⁻¹ • (x - c))) := by
      refine tendsto_const_nhds.add (Tendsto.smul_const (Tendsto.inv₀ ?_ one_ne_zero) _)
      have h : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have h' : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h
      rwa [sub_zero] at h'
    rw [inv_one, one_smul, add_sub_cancel] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (Ω.isOpen.mem_nhds hx)).exists
    exact mem_iUnion.2 ⟨k, hk⟩
  -- each `A k` lies in the compact set `c + s k (closure Ω - c) ⊆ Ω`
  have hK : ∀ k, IsCompact ((fun y ↦ c + s k • (y - c)) '' closure (Ω : Set E)) := fun k ↦
    hΩb.isCompact_closure.image
      (continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const)))
  have hKΩ : ∀ k, (fun y ↦ c + s k • (y - c)) '' closure (Ω : Set E) ⊆ Ω := by
    rintro k _ ⟨y, hy, rfl⟩
    have h := hΩc.add_smul_sub_mem_interior' hy hcint (t := 1 - s k)
      ⟨by linarith [hs1 k], by linarith [hs0 k]⟩
    rw [Ω.isOpen.interior_eq] at h
    convert h using 1
    module
  have hAK : ∀ k, A k ⊆ (fun y ↦ c + s k • (y - c)) '' closure (Ω : Set E) := fun k x hx ↦
    ⟨_, subset_closure hx, (hxy k x).symm⟩
  have hpiece : ∀ k, eLpNorm (fun x ↦ f x - f (c + a • (x - c))) p (μ.restrict (A k)) ≤
      ENNReal.ofReal (R * (1 - a)) * ENNReal.ofReal (a ^ finrank ℝ E)⁻¹ ^ (1 / p.toReal) *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := fun k ↦
    hf.eLpNorm_sub_comp_homothety_le_of_subset hp1 hp (hAo k) (hK k) (hAK k) (hKΩ k) c ha0 ha1
      (hstar k) fun x hx ↦ hR x (hAΩ k hx)
  have hm : AEStronglyMeasurable (fun x ↦ f x - f (c + a • (x - c))) (μ.restrict Ω) :=
    hf.aestronglyMeasurable.sub (AEStronglyMeasurable.comp_homothety Ω.isOpen.measurableSet
      hf.aestronglyMeasurable c ha0.ne' fun x hx ↦ hΩc.add_smul_sub_mem hc hx ⟨ha0.le, ha1⟩)
  have h := eLpNorm_restrict_iUnion_le hp0 hp (fun k ↦ (hAo k).measurableSet) hAmono
    (fun k ↦ (hpiece k))
  rwa [hAU] at h

end Sobolev

end PDEResLib

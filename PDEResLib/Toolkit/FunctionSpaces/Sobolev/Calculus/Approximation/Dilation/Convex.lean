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
  `Ω` is exhausted by the open sets `A_r = {x | closedBall x r ⊆ Ω}`, `r ↓ 0`
  (`PDEResLib.shrinkOpens`), which are convex with compact closures in `Ω`; on `A_r` the
  mollifications of `f` converge in `W^{1,p}`, and the estimate on `Ω` follows by monotone
  convergence (`PDEResLib.eLpNorm_restrict_iUnion_le`,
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
  have hΩb : Bornology.IsBounded (Ω : Set E) :=
    isBounded_closedBall.subset fun x hx ↦ by simpa [dist_eq_norm] using hR x hx
  obtain ⟨δ, hδ, hcδ⟩ := isCompact_singleton.exists_subset_shrinkOpens (singleton_subset_iff.2 hc)
  -- the exhaustion by the points of distance more than `r k = δ / (k + 1)` to the complement
  let r (k : ℕ) : ℝ := δ / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by positivity
  have hrδ (k : ℕ) : r k ≤ δ := div_le_self hδ.le (by simp)
  have hA (k : ℕ) : (shrinkOpens Ω (r k) : Set E) ⊆ Ω := shrinkOpens_le (hr k).le
  have hK (k : ℕ) : closure (shrinkOpens Ω (r k) : Set E) ⊆ Ω := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx _ (hr k)
    exact mem_shrinkOpens.1 hy (mem_closedBall.2 hxy.le)
  have h := eLpNorm_restrict_iUnion_le (zero_lt_one.trans_le hp1).ne' hp
    (fun k ↦ (shrinkOpens Ω (r k)).isOpen.measurableSet)
    (fun k l hkl ↦ shrinkOpens_anti (show δ / _ ≤ δ / _ by gcongr)) fun k ↦
      hf.eLpNorm_sub_comp_homothety_le_of_subset hp1 hp (shrinkOpens Ω (r k)).isOpen
        (hΩb.subset (hA k)).isCompact_closure subset_closure (hK k) c ha0 ha1
        (fun x hx t ht ↦ (convex_shrinkOpens hΩc _).add_smul_sub_mem
          (shrinkOpens_anti (hrδ k) (hcδ rfl)) hx ⟨ha0.le.trans ht.1, ht.2⟩)
        fun x hx ↦ hR x (hA k hx)
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa [r, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  rwa [show (⋃ k, (shrinkOpens Ω (r k) : Set E)) = Ω from Subset.antisymm (iUnion_subset hA)
    fun x hx ↦ mem_iUnion.2 (hlim.eventually (eventually_mem_shrinkOpens hx)).exists] at h

end Sobolev

end PDEResLib

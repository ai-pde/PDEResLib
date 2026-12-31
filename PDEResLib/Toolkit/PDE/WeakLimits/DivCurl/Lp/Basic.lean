import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Weak.Local
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.IntegrationByParts

/-!
# Divergence and curl of `Lᵖ` fields

For conjugate exponents `p` and `q`, the dual of `W₀^{1,q}(Ω)` is the space `W^{-1,p}(Ω)`. This file
defines the divergence and the curl of a field `w ∈ Lᵖ(Ω; E)` as elements of this dual, and proves
the two limit lemmas used in the `Lᵖ`–`L^q` div–curl lemma.

## Main definitions

* `PDEResLib.WkpDual.divergence μ Ω p q`: `⟨div w, v⟩ = -∫_Ω Dv(w)` for `v ∈ W₀^{1,q}(Ω)`.
* `PDEResLib.WkpDual.curl μ Ω p q a c`: the component `∂_a ⟪c, u⟫ - ∂_c ⟪a, u⟫` of the curl.

## Main results

* `PDEResLib.tendsto_apply_of_tendsto_of_weakTendsto`: `ℓₖ → ℓ` in `X*` and `xₖ ⇀ x` in `X` imply
  `ℓₖ(xₖ) → ℓ(x)`.
* `PDEResLib.tendsto_integral_mul_apply`: if `Vₖ ⇀ V` in `W^{1,q}(E)`, `uₖ ⇀ u` in `Lᵖ(Ω)` and `Λ`
  is a continuous covector field with compact support in `Ω`, then `∫_Ω Vₖ Λ(uₖ) → ∫_Ω V Λ(u)`.
-/

open MeasureTheory TopologicalSpace Filter Topology Set Function WeakConv
open scoped ENNReal NNReal Distributions RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-- **Strong convergence of functionals and weak convergence of vectors**: if `ℓₖ → ℓ` in `X*` and
`xₖ ⇀ x` in `X`, then `ℓₖ(xₖ) → ℓ(x)`. -/
theorem tendsto_apply_of_tendsto_of_weakTendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ℓ : ℕ → StrongDual ℝ X} {ℓ₀ : StrongDual ℝ X} {x : ℕ → X} {x₀ : X}
    (hℓ : Tendsto ℓ atTop (𝓝 ℓ₀)) (hx : WeakTendsto x x₀) :
    Tendsto (fun k ↦ ℓ k (x k)) atTop (𝓝 (ℓ₀ x₀)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_weakTendsto hx
  have h1 : Tendsto (fun k ↦ (ℓ k - ℓ₀) (x k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ((ℓ k - ℓ₀).le_opNorm (x k)).trans
      (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hℓ).mul_const C
  simpa using h1.add (hx ℓ₀)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

/-! ### Divergence and curl -/

namespace WkpDual

variable (μ Ω p q) in
/-- The **divergence** of `w ∈ Lᵖ(Ω; E)` as an element of the dual `W^{-1,p}(Ω)` of `W₀^{1,q}(Ω)`:
`⟨div w, v⟩ = -∫_Ω Dv(w)`. -/
def divergence : Lp E p (μ.restrict Ω) →L[ℝ] StrongDual ℝ (WkpZero μ Ω q 1 ℝ) :=
  -((ContinuousLinearMap.compL ℝ (WkpZero μ Ω q 1 ℝ) (Lp (E →L[ℝ] ℝ) q (μ.restrict Ω)) ℝ).flip
    ((WkpSpace.fderivLpCLM μ Ω q ℝ le_rfl).comp (WkpZero μ Ω q 1 ℝ).subtypeL)).comp
      ((ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ).lpPairing (μ.restrict Ω) p q)

/-- `⟨div w, v⟩ = -∫_Ω Dv(w)`. -/
theorem divergence_apply (w : Lp E p (μ.restrict Ω)) (v : WkpZero μ Ω q 1 ℝ) :
    divergence μ Ω p q w v =
      -∫ x in Ω, weakFDeriv μ Ω (v : WkpSpace μ Ω q 1 ℝ) x (w x) ∂μ := by
  have h1 : divergence μ Ω p q w v = -((ContinuousLinearMap.apply ℝ ℝ :
      E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ).lpPairing (μ.restrict Ω) p q w
        (WkpSpace.fderivLpCLM μ Ω q ℝ le_rfl (v : WkpSpace μ Ω q 1 ℝ))) := rfl
  rw [h1, ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [WkpSpace.coeFn_fderivLpCLM (μ := μ) (Ω := Ω) le_rfl
    (v : WkpSpace μ Ω q 1 ℝ)] with x hx
  rw [hx]
  rfl

/-- The vector `⟪c, x⟫ a - ⟪a, x⟫ c`. -/
def curlVector (a c : E) : E →L[ℝ] E :=
  (innerSL ℝ c).smulRight a - (innerSL ℝ a).smulRight c

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `curlVector a c x = ⟪c, x⟫ a - ⟪a, x⟫ c`. -/
theorem curlVector_apply (a c x : E) : curlVector a c x = ⟪c, x⟫ • a - ⟪a, x⟫ • c := by
  simp [curlVector]

variable (μ Ω p q) in
/-- The component `∂_a ⟪c, u⟫ - ∂_c ⟪a, u⟫` of the **curl** of `u ∈ Lᵖ(Ω; E)`, as an element of the
dual `W^{-1,p}(Ω)` of `W₀^{1,q}(Ω)`. -/
def curl (a c : E) : Lp E p (μ.restrict Ω) →L[ℝ] StrongDual ℝ (WkpZero μ Ω q 1 ℝ) :=
  (divergence μ Ω p q).comp ((curlVector a c).compLpL p (μ.restrict Ω))

/-- `⟨curl u, v⟩ = -∫_Ω Dv(⟪c, u⟫ a - ⟪a, u⟫ c)`. -/
theorem curl_apply (a c : E) (u : Lp E p (μ.restrict Ω)) (v : WkpZero μ Ω q 1 ℝ) :
    curl μ Ω p q a c u v = -∫ x in Ω, weakFDeriv μ Ω (v : WkpSpace μ Ω q 1 ℝ) x
      (curlVector a c (u x)) ∂μ := by
  rw [curl, ContinuousLinearMap.comp_apply, divergence_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(curlVector a c).coeFn_compLpL (p := p) (μ := μ.restrict Ω) u] with x hx
  rw [hx]

end WkpDual

/-! ### Products of weakly convergent sequences -/

section Limit

variable [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [Fact (1 ≤ q)] [μ.IsAddHaarMeasure] in
omit [InnerProductSpace ℝ E] in
/-- If `|Λ| ≤ C` and `Λ` vanishes outside `K ⊆ Ω`, then `‖V Λ‖_{L^q(Ω)} ≤ C ‖V‖_{L^q(K)}`. -/
private theorem eLpNorm_smul_le [NormedSpace ℝ E]
    {Λ : E → E →L[ℝ] ℝ} (hΛ : AEStronglyMeasurable Λ μ) {C : ℝ}
    (hC : ∀ x, ‖Λ x‖ ≤ C) {K : Set E} (hΛK : support Λ ⊆ K) (hKΩ : K ⊆ Ω) {V : E → ℝ}
    (hV : AEStronglyMeasurable V μ) :
    eLpNorm (fun x ↦ V x • Λ x) q (μ.restrict Ω) ≤
      ENNReal.ofReal C * eLpNorm V q (μ.restrict K) := by
  have hm : AEStronglyMeasurable (fun x ↦ V x • Λ x) μ := hV.smul hΛ
  have hs : support (fun x ↦ V x • Λ x) ⊆ K := fun x hx ↦ hΛK fun h ↦ hx (by simp [h])
  rw [eLpNorm_restrict_eq_of_support_subset hm (hs.trans hKΩ),
    ← eLpNorm_restrict_eq_of_support_subset hm hs]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.restrict (ae_of_all _ fun x ↦ ?_) q
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [Fact (1 ≤ q)] in
/-- `L^q` on the open set `⊤` is `L^q`. -/
private theorem memLp_of_top {f : E → ℝ} (h : MemLp f q (μ.restrict ((⊤ : Opens E) : Set E))) :
    MemLp f q μ := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Fact (1 ≤ q)] [InnerProductSpace ℝ E] in
/-- The function of a Sobolev space on the whole space is measurable. -/
private theorem aestronglyMeasurable_top [NormedSpace ℝ E] (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) :
    AEStronglyMeasurable (V : E → ℝ) μ :=
  (memLp_of_top V.memWkp.memLp).aestronglyMeasurable

omit [μ.IsAddHaarMeasure] [Fact (1 ≤ q)] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For `V ∈ W^{1,q}(E)` and `Λ` continuous with compact support in `Ω`, `V Λ ∈ L^q(Ω)`. -/
theorem memLp_smul_covector [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) {Λ : E → E →L[ℝ] ℝ}
    (hΛ : Continuous Λ) (hΛc : HasCompactSupport Λ) :
    MemLp (fun x ↦ V x • Λ x) q (μ.restrict Ω) := by
  obtain ⟨C, hC⟩ := hΛc.exists_bound_of_continuous hΛ
  refine ((memLp_of_top V.memWkp.memLp).restrict (Ω : Set E)).of_le_mul (c := C)
    ((aestronglyMeasurable_top V).smul hΛ.aestronglyMeasurable).restrict (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

omit [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- The product of `V Λ ∈ L^q(Ω)` and `u ∈ Lᵖ(Ω)` is integrable. -/
theorem integrable_mul_apply (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) {Λ : E → E →L[ℝ] ℝ}
    (hΛ : Continuous Λ) (hΛc : HasCompactSupport Λ) (u : Lp E p (μ.restrict Ω)) :
    Integrable (fun x ↦ V x * Λ x (u x)) (μ.restrict Ω) :=
  (memLp_one_iff_integrable.1 ((memLp_smul_covector V hΛ hΛc).norm.smul (Lp.memLp u).norm)).mono'
    (((aestronglyMeasurable_top V).restrict).mul
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hΛ.aestronglyMeasurable.restrict.prodMk (Lp.aestronglyMeasurable u))))
    (ae_of_all _ fun x ↦ by
      change ‖V x * Λ x (u x)‖ ≤ ‖V x • Λ x‖ * ‖u x‖
      rw [norm_mul, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((Λ x).le_opNorm _) (norm_nonneg _))

/-- **Limits of products**: if `Vₖ ⇀ V` in `W^{1,q}(E)`, `q < ∞`, `uₖ ⇀ u` in `Lᵖ(Ω)`, and `Λ` is a
continuous covector field with compact support in `Ω`, then `∫_Ω Vₖ Λ(uₖ) → ∫_Ω V Λ(u)`. -/
theorem tendsto_integral_mul_apply (hq : q ≠ ⊤) {V : ℕ → WkpSpace μ (⊤ : Opens E) q 1 ℝ}
    {V₀ : WkpSpace μ (⊤ : Opens E) q 1 ℝ} (hV : WeakTendsto V V₀)
    {u : ℕ → Lp E p (μ.restrict Ω)} {u₀ : Lp E p (μ.restrict Ω)} (hu : WeakTendsto u u₀)
    {Λ : E → E →L[ℝ] ℝ} (hΛ : Continuous Λ) (hΛc : HasCompactSupport Λ)
    (hΛΩ : tsupport Λ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x in Ω, V k x * Λ x (u k x) ∂μ) atTop
      (𝓝 (∫ x in Ω, V₀ x * Λ x (u₀ x) ∂μ)) := by
  obtain ⟨C, hC⟩ := hΛc.exists_bound_of_continuous hΛ
  let y (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) : Lp (E →L[ℝ] ℝ) q (μ.restrict Ω) :=
    (memLp_smul_covector V hΛ hΛc).toLp _
  let B := ((ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ).lpPairing
    (μ.restrict Ω) p q).flip
  have hB (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) (u : Lp E p (μ.restrict Ω)) :
      ∫ x in Ω, V x * Λ x (u x) ∂μ = B (y V) u := by
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_smul_covector V hΛ hΛc).coeFn_toLp] with x hx
    rw [hx]
    rfl
  simp only [hB]
  refine tendsto_apply_of_tendsto_of_weakTendsto ((B.continuous.tendsto _).comp ?_) hu
  -- strong convergence of `Vₖ Λ`
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have h1 := WkpSpace.tendsto_eLpNorm_restrict_of_weakTendsto hq hV hΛc (subset_univ _)
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h1 (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun k ↦ ?_
  refine le_trans (le_of_eq ?_) (eLpNorm_smul_le (q := q) (Ω := Ω) hΛ.aestronglyMeasurable hC
    (subset_tsupport Λ) hΛΩ ((aestronglyMeasurable_top (V k)).sub (aestronglyMeasurable_top V₀)))
  congr 1
  funext x
  exact (sub_smul _ _ _).symm

end Limit

end PDEResLib

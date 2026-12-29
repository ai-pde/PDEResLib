import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Lemma
import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Lp.Basic
import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Lp.Resolvent

/-!
# The div–curl lemma in `Lᵖ` and `L^q`

Let `Ω ⊆ ℝⁿ` be open, `1 < p < ∞`, `1/p + 1/q = 1`, `uₖ ⇀ u` in `Lᵖ(Ω; ℝⁿ)` and `wₖ ⇀ w` in
`L^q(Ω; ℝⁿ)`. If `(curl uₖ)` is relatively compact in `W^{-1,p}(Ω)` and `(div wₖ)` is relatively
compact in `W^{-1,q}(Ω)`, then `uₖ · wₖ → u · w` in the sense of distributions (Murat, Tartar).

## Main results

* `PDEResLib.div_curl_lemma_Lp`: **the div–curl lemma** for `uₖ ∈ Lᵖ` and `wₖ ∈ L^q`.
* `PDEResLib.WkpDual.curl_eq_zero_of_hasWeakFDeriv`: a weak gradient has zero curl.
* `PDEResLib.div_curl_lemma_Lp_gradient`: the lemma for `uₖ` weak gradients.

## Implementation notes

Write `gᵢ = φ wᵢ` and `fᵢ = χ uᵢ`, with `χ = 1` on the support of `φ`. With the operators of
`exists_resolvent`, `gᵢ = R gᵢ - Σⱼ ∂ⱼ Gⱼ gᵢ`, and
`Σⱼ ∂ⱼ Gⱼ gᵢ = Σⱼ ∂ⱼ (Gⱼ gᵢ - Gᵢ gⱼ) + Σⱼ ∂ⱼ Gᵢ gⱼ`. The pairing of `fᵢ` with the first sum is a
pairing of `curl u` with a function of `W₀^{1,q}`; the second sum is moved to `fᵢ` and gives a
pairing of `div w` with a function of `W₀^{1,p}`. All other terms are products of a weakly and a
locally strongly convergent sequence.
-/

open MeasureTheory TopologicalSpace Filter Topology Set WeakConv
open scoped ENNReal NNReal Distributions RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕖" => EuclideanSpace.basisFun (Fin n) ℝ

variable {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-! ### Components of a cut-off field -/

section ExtComp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} {O : Opens E}

omit [Fact (1 ≤ p)] in
/-- `ψ ⟪c, u⟫`, extended by zero, is in `Lᵖ`. -/
private theorem memLp_extComp (ψ : 𝓓(O, ℝ)) (c : E) (u : Lp E p (μ.restrict O)) :
    MemLp ((O : Set E).indicator fun x ↦ ψ x * ⟪c, u x⟫) p μ := by
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  refine (memLp_indicator_iff_restrict O.isOpen.measurableSet.nullMeasurableSet).2 ?_
  have h1 : MemLp (fun x ↦ ⟪c, u x⟫) p (μ.restrict O) := (innerSL ℝ c).comp_memLp' (Lp.memLp u)
  refine h1.of_le_mul (c := C) (ψ.continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- `extComp` as a linear map. -/
private def extCompₗ (ψ : 𝓓(O, ℝ)) (c : E) : Lp E p (μ.restrict O) →ₗ[ℝ] Lp ℝ p μ where
  toFun u := (memLp_extComp ψ c u).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(ae_restrict_iff' O.isOpen.measurableSet).1 (Lp.coeFn_add f g)] with x hx
    by_cases h : x ∈ (O : Set E)
    · simp only [Set.indicator_of_mem h, hx h, Pi.add_apply, inner_add_right, mul_add]
    · simp [Set.indicator_of_notMem h]
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(ae_restrict_iff' O.isOpen.measurableSet).1 (Lp.coeFn_smul a f)] with x hx
    by_cases h : x ∈ (O : Set E)
    · simp only [Set.indicator_of_mem h, hx h, Pi.smul_apply, inner_smul_right, smul_eq_mul]
      ring
    · simp [Set.indicator_of_notMem h]

omit [Fact (1 ≤ p)] in
/-- `extCompₗ` is bounded. -/
private theorem exists_norm_extCompₗ_le (ψ : 𝓓(O, ℝ)) (c : E) :
    ∃ C : ℝ, ∀ u : Lp E p (μ.restrict O), ‖extCompₗ (μ := μ) ψ c u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C * ‖c‖, fun u ↦ ?_⟩
  have hm : AEStronglyMeasurable (fun x ↦ ψ x * ⟪c, u x⟫) (μ.restrict O) :=
    ψ.continuous.aestronglyMeasurable.mul
      ((innerSL ℝ c).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  have h : eLpNorm ((O : Set E).indicator fun x ↦ ψ x * ⟪c, u x⟫) p μ ≤
      ENNReal.ofReal (C * ‖c‖) * eLpNorm u p (μ.restrict O) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict O.isOpen.measurableSet.nullMeasurableSet]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (ae_of_all _ fun x ↦ ?_) p
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hC x) (norm_inner_le_norm _ _) (norm_nonneg _) hC0
  refine (Lp.norm_toLp _ (memLp_extComp ψ c u)).trans_le ?_
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.eLpNorm_ne_top u)) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Lp.norm_def]

variable (p μ) in
/-- `u ↦ ψ ⟪c, u⟫`, extended by zero, from `Lᵖ(Ω; E)` to `Lᵖ(E)`. -/
private def extComp (ψ : 𝓓(O, ℝ)) (c : E) : Lp E p (μ.restrict O) →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous (extCompₗ (μ := μ) (p := p) ψ c)
    (exists_norm_extCompₗ_le (μ := μ) (p := p) ψ c).choose
    (exists_norm_extCompₗ_le (μ := μ) (p := p) ψ c).choose_spec

/-- `extComp ψ c u` is `ψ ⟪c, u⟫` on `Ω` and zero outside. -/
private theorem coeFn_extComp (ψ : 𝓓(O, ℝ)) (c : E) (u : Lp E p (μ.restrict O)) :
    extComp p μ ψ c u =ᵐ[μ] (O : Set E).indicator fun x ↦ ψ x * ⟪c, u x⟫ :=
  (memLp_extComp ψ c u).coeFn_toLp

/-- Integrals of `extComp ψ c u` are integrals over `Ω`. -/
private theorem integral_extComp_mul (ψ : 𝓓(O, ℝ)) (c : E) (u : Lp E p (μ.restrict O))
    (h : E → ℝ) : ∫ x, extComp p μ ψ c u x * h x ∂μ = ∫ x in O, ψ x * ⟪c, u x⟫ * h x ∂μ := by
  rw [← integral_indicator O.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_extComp ψ c u] with x hx
  rw [hx]
  by_cases h' : x ∈ (O : Set E)
  · simp only [Set.indicator_of_mem h']
  · simp [Set.indicator_of_notMem h']

/-- `∫ (χ ⟪c, u⟫) V`, written with a covector field on `Ω`. -/
private theorem integral_extComp_mul_eq (χ : 𝓓(O, ℝ)) (c : E) (u : Lp E p (μ.restrict O))
    (V : E → ℝ) :
    ∫ x, extComp p μ χ c u x * V x ∂μ = ∫ x in O, V x * (χ x • innerSL ℝ c) (u x) ∂μ := by
  rw [integral_extComp_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- The pairing of two cut-off fields: if `χ = 1` on the support of `φ`, then
`∫_Ω φ ⟪u, w⟫ = Σᵢ ∫ (χ uᵢ) (φ wᵢ)`. -/
private theorem setIntegral_mul_inner_eq_sum {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {φ χ : 𝓓(O, ℝ)} (hχ : ∀ x ∈ tsupport φ, χ x = 1) (u : Lp E p (μ.restrict O))
    (w : Lp E q (μ.restrict O)) :
    ∫ x in O, φ x * ⟪u x, w x⟫ ∂μ =
      ∑ i, ∫ x, extComp p μ χ (b i) u x * extComp q μ φ (b i) w x ∂μ := by
  have hi (i : ι) : Integrable (fun x ↦ extComp p μ χ (b i) u x * extComp q μ φ (b i) w x) μ :=
    memLp_one_iff_integrable.1 ((Lp.memLp (extComp p μ χ (b i) u)).smul
      (Lp.memLp (extComp q μ φ (b i) w)))
  rw [← integral_finsetSum _ fun i _ ↦ hi i, ← integral_indicator O.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i ↦ coeFn_extComp χ (b i) u,
    ae_all_iff.2 fun i ↦ coeFn_extComp φ (b i) w] with x h1 h2
  simp only [h1, h2]
  by_cases h : x ∈ (O : Set E)
  · simp only [Set.indicator_of_mem h]
    by_cases hx : x ∈ tsupport φ
    · rw [hχ x hx, ← b.sum_inner_mul_inner (u x) (w x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (b i) (u x)]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · simp [Set.indicator_of_notMem h]

end ExtComp

/-! ### Pairings with the differential of a Sobolev function -/

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {O : Opens E}

/-- `∂ₐ V` for `V ∈ W^{1,q}(E)`. -/
private def pd (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) (a : E) (x : E) : ℝ := weakFDeriv μ ⊤ V x a

omit [Fact (1 ≤ q)] [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The differential of `V ∈ W^{1,q}(E)` is in `L^q(E)`. -/
private theorem memLp_weakFDeriv_top [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) :
    MemLp (weakFDeriv μ ⊤ V) q μ := by
  have h := V.memWkp.memLp_weakFDeriv le_rfl
  generalize weakFDeriv μ ⊤ (V : E → ℝ) = f at h ⊢
  rwa [Opens.coe_top, Measure.restrict_univ] at h

variable [ENNReal.HolderConjugate p q]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] [μ.IsAddHaarMeasure] in
/-- `f ∂ₐV` is integrable for `f ∈ Lᵖ`. -/
private theorem integrable_mul_pd (f : Lp ℝ p μ) (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) (a : E) :
    Integrable (fun x ↦ f x * pd V a x) μ :=
  memLp_one_iff_integrable.1 ((Lp.memLp f).smul
    ((ContinuousLinearMap.apply ℝ ℝ a).comp_memLp' (memLp_weakFDeriv_top V)))

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] [μ.IsAddHaarMeasure] in
/-- `∫ f ∂ₐ(V - V') = ∫ f ∂ₐV - ∫ f ∂ₐV'`. -/
private theorem integral_mul_pd_sub (f : Lp ℝ p μ) (V V' : WkpSpace μ (⊤ : Opens E) q 1 ℝ)
    (a : E) : ∫ x, f x * pd (V - V') a x ∂μ =
      ∫ x, f x * pd V a x ∂μ - ∫ x, f x * pd V' a x ∂μ := by
  rw [← integral_sub (integrable_mul_pd f V a) (integrable_mul_pd f V' a)]
  have h1 := ((V.memWkp.hasWeakFDeriv_weakFDeriv le_rfl).sub
    (V'.memWkp.hasWeakFDeriv_weakFDeriv le_rfl)).weakFDeriv_ae_eq
  have h2 : ((V - V' : WkpSpace μ (⊤ : Opens E) q 1 ℝ) : E → ℝ) =ᵐ[μ.restrict (⊤ : Opens E)]
      (V : E → ℝ) - V' := Lp.coeFn_sub V.toLp V'.toLp
  have h3 := (weakFDeriv_congr_ae h2).trans h1
  have h4 : ∀ᵐ x ∂μ, weakFDeriv μ ⊤ (V - V' : WkpSpace μ (⊤ : Opens E) q 1 ℝ) x =
      weakFDeriv μ ⊤ V x - weakFDeriv μ ⊤ V' x := by
    have h5 : ∀ᵐ x ∂μ.restrict ((⊤ : Opens E) : Set E), weakFDeriv μ ⊤
      (V - V' : WkpSpace μ (⊤ : Opens E) q 1 ℝ) x = weakFDeriv μ ⊤ V x - weakFDeriv μ ⊤ V' x := h3
    generalize weakFDeriv μ ⊤ ((V - V' : WkpSpace μ (⊤ : Opens E) q 1 ℝ) : E → ℝ) = f₁,
      weakFDeriv μ ⊤ (V : E → ℝ) = f₂, weakFDeriv μ ⊤ (V' : E → ℝ) = f₃ at h5 ⊢
    rwa [Opens.coe_top, Measure.restrict_univ] at h5
  refine integral_congr_ae ?_
  filter_upwards [h4] with x hx
  simp only [pd, hx, sub_apply, mul_sub]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] [μ.IsAddHaarMeasure] in
/-- Pairing of `f` with `g = V - Σⱼ ∂ⱼ Wⱼ`. -/
private theorem integral_mul_eq_sub_sum {ι : Type*} [Fintype ι] (b : ι → E) (f : Lp ℝ p μ)
    {g : E → ℝ} (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) (W : ι → WkpSpace μ (⊤ : Opens E) q 1 ℝ)
    (h : ∀ᵐ x ∂μ, g x = V x - ∑ j, weakFDeriv μ ⊤ (W j) x (b j)) :
    ∫ x, f x * g x ∂μ = ∫ x, f x * V x ∂μ - ∑ j, ∫ x, f x * pd (W j) (b j) x ∂μ := by
  have hV : Integrable (fun x ↦ f x * V x) μ := by
    have h1 := V.memWkp.memLp
    have h2 : MemLp (V : E → ℝ) q μ := by
      generalize (V : E → ℝ) = v at h1 ⊢
      rwa [Opens.coe_top, Measure.restrict_univ] at h1
    exact memLp_one_iff_integrable.1 ((Lp.memLp f).smul h2)
  rw [← integral_finsetSum _ fun j _ ↦ integrable_mul_pd f (W j) (b j),
    ← integral_sub hV (integrable_finsetSum _ fun j _ ↦ integrable_mul_pd f (W j) (b j))]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, mul_sub, Finset.mul_sum]
  rfl

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] [μ.IsAddHaarMeasure] in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `χ DV(z)` is integrable on `Ω` for `z ∈ Lᵖ(Ω)`. -/
private theorem integrable_mul_weakFDeriv_apply [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (χ : 𝓓(O, ℝ))
    (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) (z : Lp E p (μ.restrict O)) :
    Integrable (fun x ↦ χ x * weakFDeriv μ ⊤ V x (z x)) (μ.restrict O) := by
  obtain ⟨C, hC⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  have h1 := (memLp_weakFDeriv_top V).restrict (O : Set E)
  refine Integrable.bdd_mul ?_ χ.continuous.aestronglyMeasurable (ae_of_all _ hC)
  exact (memLp_one_iff_integrable.1 (h1.norm.smul (Lp.memLp z).norm)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (h1.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable z)))
    (ae_of_all _ fun x ↦ (weakFDeriv μ ⊤ V x).le_opNorm _)

/-- **Localisation of the divergence**: `∫_Ω χ DV(z) = -⟨div z, χ V⟩ - ∫_Ω V Dχ(z)`. -/
private theorem setIntegral_mul_weakFDeriv_apply (hq : q ≠ ⊤) (χ : 𝓓(O, ℝ))
    (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) (z : Lp E p (μ.restrict O)) :
    ∫ x in O, χ x * weakFDeriv μ ⊤ V x (z x) ∂μ =
      -WkpDual.divergence μ O p q z (WkpZero.testMul μ hq le_top χ V) -
        ∫ x in O, V x * fderiv ℝ χ x (z x) ∂μ := by
  have hi := integrable_mul_apply V (χ.contDiff.continuous_fderiv (by simp))
    (χ.hasCompactSupport.fderiv ℝ) z
  rw [WkpDual.divergence_apply, neg_neg, eq_sub_iff_add_eq,
    ← integral_add (integrable_mul_weakFDeriv_apply χ V z) hi]
  refine integral_congr_ae ?_
  filter_upwards [WkpZero.weakFDeriv_testMul (μ := μ) hq le_top χ V] with x hx
  rw [hx, add_comm]

/-- The pairing of `χ u` with the antisymmetric derivatives of `V` is a pairing with the curl of
`u`. -/
private theorem integral_curl_eq (hq : q ≠ ⊤) (χ : 𝓓(O, ℝ)) (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ)
    (u : Lp E p (μ.restrict O)) (a c : E) :
    ∫ x, extComp p μ χ c u x * pd V a x ∂μ - ∫ x, extComp p μ χ a u x * pd V c x ∂μ =
      -WkpDual.curl μ O p q a c u (WkpZero.testMul μ hq le_top χ V) -
        ∫ x in O, V x * fderiv ℝ χ x (WkpDual.curlVector a c (u x)) ∂μ := by
  have hz := (WkpDual.curlVector a c).coeFn_compLpL (p := p) (μ := μ.restrict O) u
  have h1 := setIntegral_mul_weakFDeriv_apply hq χ V
    ((WkpDual.curlVector a c).compLpL p (μ.restrict O) u)
  have h2 : ∫ x in O, V x * fderiv ℝ χ x ((WkpDual.curlVector a c).compLpL p (μ.restrict O) u x) ∂μ
      = ∫ x in O, V x * fderiv ℝ χ x (WkpDual.curlVector a c (u x)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hz] with x hx
    rw [hx]
  rw [WkpDual.curl, ContinuousLinearMap.comp_apply, ← h2, ← h1,
    ← integral_sub (integrable_mul_pd _ V a) (integrable_mul_pd _ V c),
    ← integral_indicator O.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_extComp χ c u, coeFn_extComp χ a u,
    (ae_restrict_iff' O.isOpen.measurableSet).1 hz] with x h3 h4 h5
  rw [h3, h4]
  by_cases h : x ∈ (O : Set E)
  · simp only [Set.indicator_of_mem h, h5 h, WkpDual.curlVector_apply, map_sub, map_smul, pd,
      smul_eq_mul]
    ring
  · simp [Set.indicator_of_notMem h]

/-- The pairing of `φ w` with the gradient of `V` is a pairing with the divergence of `w`. -/
private theorem sum_integral_div_eq (hq : q ≠ ⊤) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : 𝓓(O, ℝ)) (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ)
    (w : Lp E p (μ.restrict O)) :
    ∑ j, ∫ x, extComp p μ φ (b j) w x * pd V (b j) x ∂μ =
      -WkpDual.divergence μ O p q w (WkpZero.testMul μ hq le_top φ V) -
        ∫ x in O, V x * fderiv ℝ φ x (w x) ∂μ := by
  rw [← setIntegral_mul_weakFDeriv_apply hq φ V w,
    ← integral_finsetSum _ fun j _ ↦ integrable_mul_pd _ V (b j),
    ← integral_indicator O.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun j ↦ coeFn_extComp φ (b j) w] with x h1
  simp only [h1]
  by_cases h : x ∈ (O : Set E)
  · simp only [Set.indicator_of_mem h]
    conv_rhs => rw [← b.sum_repr (w x), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, b.repr_apply_apply, smul_eq_mul, pd, mul_assoc]
  · simp [Set.indicator_of_notMem h]

end Pairing

/-! ### The decomposition of `∫ φ u · w` -/

/-- A double sum `Σᵢⱼ aᵢⱼ` in terms of the antisymmetric combinations `(aᵢⱼ - bᵢⱼ) - (bⱼᵢ - aⱼᵢ)`
and of `Σᵢⱼ bᵢⱼ`. -/
private theorem sum_eq_half_sum_add {ι : Type*} [Fintype ι] (a b : ι → ι → ℝ) :
    ∑ i, ∑ j, a i j =
      (1 / 2) * ∑ i, ∑ j, ((a i j - b i j) - (b j i - a j i)) + ∑ i, ∑ j, b i j := by
  have h1 : ∑ i, ∑ j, ((a i j - b i j) - (b j i - a j i)) =
      2 * ∑ i, ∑ j, a i j - 2 * ∑ i, ∑ j, b i j := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ b j i), Finset.sum_comm (f := fun i j ↦ a j i)]
    ring
  rw [h1]
  ring

section Decomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {O : Opens E}
  {ι : Type*} [Fintype ι]

/-- The operators used in the proof of the div–curl lemma: `g = R g - Σᵢ ∂ᵢ Gᵢ g` on `L^q`, and
`∫ f ∂ⱼ(Gᵢ g) = ∫ ∂ⱼ(Gᵢ' f) g`. -/
private structure ResolventPair (μ : Measure E) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (b : OrthonormalBasis ι ℝ E) where
  /-- The resolvent. -/
  R : Lp ℝ q μ →L[ℝ] WkpSpace μ (⊤ : Opens E) q 1 ℝ
  /-- The derivatives of the resolvent on `L^q`. -/
  G : ι → Lp ℝ q μ →L[ℝ] WkpSpace μ (⊤ : Opens E) q 1 ℝ
  /-- The derivatives of the resolvent on `Lᵖ`. -/
  G' : ι → Lp ℝ p μ →L[ℝ] WkpSpace μ (⊤ : Opens E) p 1 ℝ
  eq_sub : ∀ g, ∀ᵐ x ∂μ, g x = R g x - ∑ i, weakFDeriv μ ⊤ (G i g) x (b i)
  symm : ∀ i j f g, ∫ x, f x * weakFDeriv μ ⊤ (G i g) x (b j) ∂μ =
    ∫ x, weakFDeriv μ ⊤ (G' i f) x (b j) * g x ∂μ

variable {b : OrthonormalBasis ι ℝ E}

/-- `Gⱼ (φ wᵢ) - Gᵢ (φ wⱼ)`, as an operator in `w`. -/
private def ResolventPair.F (P : ResolventPair μ p q b) (φ : 𝓓(O, ℝ)) (i j : ι) :
    Lp E q (μ.restrict O) →L[ℝ] WkpSpace μ (⊤ : Opens E) q 1 ℝ :=
  (P.G j).comp (extComp q μ φ (b i)) - (P.G i).comp (extComp q μ φ (b j))

/-- `Gᵢ' (χ uᵢ)`, as an operator in `u`. -/
private def ResolventPair.D (P : ResolventPair μ p q b) (χ : 𝓓(O, ℝ)) (i : ι) :
    Lp E p (μ.restrict O) →L[ℝ] WkpSpace μ (⊤ : Opens E) p 1 ℝ :=
  (P.G' i).comp (extComp p μ χ (b i))

variable [ENNReal.HolderConjugate p q]

/-- **The decomposition of `∫ φ u · w`**: with the operators `R`, `Gᵢ`, `Gᵢ'` it is a sum of
pairings with the curl of `u`, of pairings with the divergence of `w`, and of terms of lower order.
-/
private theorem setIntegral_mul_inner_eq_decomposition (hp2 : p ≠ ⊤)
    (hq2 : q ≠ ⊤) (P : ResolventPair μ p q b) {φ χ : 𝓓(O, ℝ)} (hχ : ∀ x ∈ tsupport φ, χ x = 1)
    (u : Lp E p (μ.restrict O)) (w : Lp E q (μ.restrict O)) :
    ∫ x in O, φ x * ⟪u x, w x⟫ ∂μ =
      ∑ i, ∫ x in O, P.R (extComp q μ φ (b i) w) x * (χ x • innerSL ℝ (b i)) (u x) ∂μ -
      ((1 / 2) * ∑ i, ∑ j,
        (-WkpDual.curl μ O p q (b j) (b i) u (WkpZero.testMul μ hq2 le_top χ (P.F φ i j w)) -
          ∫ x in O, P.F φ i j w x * fderiv ℝ χ x (WkpDual.curlVector (b j) (b i) (u x)) ∂μ) +
      ∑ i, (-WkpDual.divergence μ O q p w (WkpZero.testMul μ hp2 le_top φ (P.D χ i u)) -
          ∫ x in O, P.D χ i u x * fderiv ℝ φ x (w x) ∂μ)) := by
  let f (i : ι) := extComp p μ χ (b i) u
  let g (i : ι) := extComp q μ φ (b i) w
  let J (i : ι) (V : WkpSpace μ (⊤ : Opens E) q 1 ℝ) (j : ι) : ℝ := ∫ x, f i x * pd V (b j) x ∂μ
  -- the terms of the decomposition
  have h1 (i) : ∫ x, f i x * g i x ∂μ =
      ∫ x in O, P.R (g i) x * (χ x • innerSL ℝ (b i)) (u x) ∂μ - ∑ j, J i (P.G j (g i)) j := by
    rw [← integral_extComp_mul_eq]
    exact integral_mul_eq_sub_sum b (f i) (P.R (g i)) (fun j ↦ P.G j (g i)) (P.eq_sub (g i))
  have h2 (i j) : (J i (P.G j (g i)) j - J i (P.G i (g j)) j) -
      (J j (P.G j (g i)) i - J j (P.G i (g j)) i) =
      -WkpDual.curl μ O p q (b j) (b i) u (WkpZero.testMul μ hq2 le_top χ (P.F φ i j w)) -
        ∫ x in O, P.F φ i j w x * fderiv ℝ χ x (WkpDual.curlVector (b j) (b i) (u x)) ∂μ := by
    have h : P.F φ i j w = P.G j (g i) - P.G i (g j) := rfl
    rw [← integral_curl_eq hq2 χ (P.F φ i j w) u (b j) (b i), h, integral_mul_pd_sub,
      integral_mul_pd_sub]
  have h3 (i) : ∑ j, J i (P.G i (g j)) j =
      -WkpDual.divergence μ O q p w (WkpZero.testMul μ hp2 le_top φ (P.D χ i u)) -
          ∫ x in O, P.D χ i u x * fderiv ℝ φ x (w x) ∂μ := by
    rw [← sum_integral_div_eq hp2 b φ (P.D χ i u) w]
    refine Finset.sum_congr rfl fun j _ ↦ (P.symm i j (f i) (g j)).trans ?_
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [setIntegral_mul_inner_eq_sum b hχ u w]
  refine (Finset.sum_congr rfl fun i _ ↦ h1 i).trans ?_
  rw [Finset.sum_sub_distrib, sum_eq_half_sum_add (fun i j ↦ J i (P.G j (g i)) j)
    fun i j ↦ J i (P.G i (g j)) j]
  simp only [h2, h3]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The differential of a test function, composed with a linear map, is a continuous covector field
with compact support. -/
private theorem fderiv_comp_props [NormedSpace ℝ E] (χ : 𝓓(O, ℝ)) (A : E →L[ℝ] E) :
    Continuous (fun x ↦ (fderiv ℝ χ x).comp A) ∧ HasCompactSupport (fun x ↦ (fderiv ℝ χ x).comp A) ∧
      tsupport (fun x ↦ (fderiv ℝ χ x).comp A) ⊆ O := by
  have hs : tsupport (fun x ↦ (fderiv ℝ χ x).comp A) ⊆ tsupport χ := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
    refine tsupport_fderiv_subset ℝ (subset_tsupport _ fun h ↦ hx ?_)
    simp [h]
  exact ⟨(χ.contDiff.continuous_fderiv (by simp)).clm_comp continuous_const,
    χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans χ.tsupport_subset⟩

/-- Convergence of the terms with `R`. -/
private theorem tendsto_term_R (hq2 : q ≠ ⊤) (P : ResolventPair μ p q b)
    {u : ℕ → Lp E p (μ.restrict O)} {w : ℕ → Lp E q (μ.restrict O)}
    {u₀ : Lp E p (μ.restrict O)} {w₀ : Lp E q (μ.restrict O)} (hu : WeakTendsto u u₀)
    (hw : WeakTendsto w w₀) (φ χ : 𝓓(O, ℝ)) (i : ι) :
    Tendsto (fun k ↦ ∫ x in O, P.R (extComp q μ φ (b i) (w k)) x *
        (χ x • innerSL ℝ (b i)) (u k x) ∂μ) atTop
      (𝓝 (∫ x in O, P.R (extComp q μ φ (b i) w₀) x * (χ x • innerSL ℝ (b i)) (u₀ x) ∂μ)) := by
  have hs : tsupport (fun x ↦ χ x • innerSL ℝ (b i)) ⊆ tsupport χ :=
    tsupport_smul_subset_left _ _
  have hV : WeakTendsto (fun k ↦ P.R (extComp q μ φ (b i) (w k)))
      (P.R (extComp q μ φ (b i) w₀)) := (hw.map (extComp q μ φ (b i))).map P.R
  exact tendsto_integral_mul_apply (Λ := fun x ↦ χ x • innerSL ℝ (b i)) hq2 hV hu
    (χ.continuous.smul continuous_const)
    (χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans χ.tsupport_subset)

/-- Convergence of the terms with a derivative of the cutoff function. -/
private theorem tendsto_term_fderiv (hq2 : q ≠ ⊤) {V : ℕ → WkpSpace μ (⊤ : Opens E) q 1 ℝ}
    {V₀ : WkpSpace μ (⊤ : Opens E) q 1 ℝ} {u : ℕ → Lp E p (μ.restrict O)}
    {u₀ : Lp E p (μ.restrict O)} (hV : WeakTendsto V V₀) (hu : WeakTendsto u u₀) (χ : 𝓓(O, ℝ))
    (A : E →L[ℝ] E) :
    Tendsto (fun k ↦ ∫ x in O, V k x * fderiv ℝ χ x (A (u k x)) ∂μ) atTop
      (𝓝 (∫ x in O, V₀ x * fderiv ℝ χ x (A (u₀ x)) ∂μ)) := by
  obtain ⟨h1, h2, h3⟩ := fderiv_comp_props χ A
  exact tendsto_integral_mul_apply (Λ := fun x ↦ (fderiv ℝ χ x).comp A) hq2 hV hu h1 h2 h3

/-- The div–curl lemma for convergent divergence and curl, given the operators. -/
private theorem tendsto_of_resolventPair (hp2 : p ≠ ⊤) (hq2 : q ≠ ⊤)
    (P : ResolventPair μ p q b) {u : ℕ → Lp E p (μ.restrict O)} {w : ℕ → Lp E q (μ.restrict O)}
    {u₀ : Lp E p (μ.restrict O)} {w₀ : Lp E q (μ.restrict O)} (hu : WeakTendsto u u₀)
    (hw : WeakTendsto w w₀)
    (hdiv : Tendsto (fun k ↦ WkpDual.divergence μ O q p (w k)) atTop
      (𝓝 (WkpDual.divergence μ O q p w₀)))
    (hcurl : ∀ i j, Tendsto (fun k ↦ WkpDual.curl μ O p q (b i) (b j) (u k)) atTop
      (𝓝 (WkpDual.curl μ O p q (b i) (b j) u₀))) (φ : 𝓓(O, ℝ)) :
    Tendsto (fun k ↦ ∫ x in O, φ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in O, φ x * ⟪u₀ x, w₀ x⟫ ∂μ)) := by
  obtain ⟨χ, hχ, -⟩ := exists_testFunction_eq_one_on φ.hasCompactSupport φ.tsupport_subset
  simp only [setIntegral_mul_inner_eq_decomposition hp2 hq2 P hχ]
  refine (tendsto_finsetSum _ fun i _ ↦ ?_).sub (((tendsto_finsetSum _ fun i _ ↦
    tendsto_finsetSum _ fun j _ ↦ Tendsto.sub (Tendsto.neg ?_) ?_).const_mul _).add
      (tendsto_finsetSum _ fun i _ ↦ Tendsto.sub (Tendsto.neg ?_) ?_))
  · exact tendsto_term_R hq2 P hu hw φ χ i
  · exact tendsto_apply_of_tendsto_of_weakTendsto (hcurl j i)
      ((hw.map (P.F φ i j)).map (WkpZero.testMul μ hq2 le_top χ))
  · exact tendsto_term_fderiv hq2 (hw.map (P.F φ i j)) hu χ (WkpDual.curlVector (b j) (b i))
  · exact tendsto_apply_of_tendsto_of_weakTendsto hdiv
      ((hu.map (P.D χ i)).map (WkpZero.testMul μ hp2 le_top φ))
  · exact tendsto_term_fderiv hp2 (hu.map (P.D χ i)) hw φ (ContinuousLinearMap.id ℝ E)

end Decomposition

/-! ### From test functions to continuous functions with compact support -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {ν : Measure E} [ENNReal.HolderConjugate p q]

omit [InnerProductSpace ℝ E] [Fact (1 ≤ p)] [Fact (1 ≤ q)] [BorelSpace E] in
/-- `|u| |w|` is integrable for `u ∈ Lᵖ` and `w ∈ L^q`, with integral at most `‖u‖ ‖w‖`. -/
private theorem integral_norm_mul_norm_le (u : Lp E p ν) (w : Lp E q ν) :
    Integrable (fun x ↦ ‖u x‖ * ‖w x‖) ν ∧ ∫ x, ‖u x‖ * ‖w x‖ ∂ν ≤ ‖u‖ * ‖w‖ := by
  have hu := (Lp.memLp u).norm
  have hw := (Lp.memLp w).norm
  have hi : Integrable (fun x ↦ ‖u x‖ * ‖w x‖) ν := memLp_one_iff_integrable.1 (hu.smul hw)
  refine ⟨hi, ?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hu.aestronglyMeasurable
    hw.aestronglyMeasurable
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable u), eLpNorm_norm _ (Lp.aestronglyMeasurable w)] at h
  have h1 : ∫ x, ‖u x‖ * ‖w x‖ ∂ν =
      (eLpNorm ((fun x ↦ ‖u x‖) • fun x ↦ ‖w x‖) 1 ν).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hu.aestronglyMeasurable.smul hw.aestronglyMeasurable),
      ← integral_norm_eq_lintegral_eNorm
        (hu.aestronglyMeasurable.smul hw.aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp
  rw [h1, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (Lp.eLpNorm_ne_top w)) h

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- `φ ⟪u, w⟫` is integrable for `φ` bounded and continuous. -/
private theorem integrable_mul_inner_Lp {φ : E → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) (u : Lp E p ν) (w : Lp E q ν) :
    Integrable (fun x ↦ φ x * ⟪u x, w x⟫) ν := by
  have h : Integrable (fun x ↦ ⟪u x, w x⟫) ν :=
    (integral_norm_mul_norm_le u w).1.mono'
      ((Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable w))
      (ae_of_all _ fun x ↦ norm_inner_le_norm (u x) (w x))
  exact h.bdd_mul (c := C) hφ.aestronglyMeasurable (ae_of_all _ hC)

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- Replacing `φ` by `ψ` changes `∫ φ ⟪u, w⟫` by at most `sup |φ - ψ| ‖u‖ ‖w‖`. -/
private theorem norm_integral_sub_le {φ ψ : E → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {C C' ε : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) (hC' : ∀ x, ‖ψ x‖ ≤ C') (h : ∀ x, ‖φ x - ψ x‖ ≤ ε)
    (u : Lp E p ν) (w : Lp E q ν) :
    ‖∫ x, φ x * ⟪u x, w x⟫ ∂ν - ∫ x, ψ x * ⟪u x, w x⟫ ∂ν‖ ≤ ε * (‖u‖ * ‖w‖) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h 0)
  obtain ⟨hi, hle⟩ := integral_norm_mul_norm_le u w
  rw [← integral_sub (integrable_mul_inner_Lp hφ hC u w) (integrable_mul_inner_Lp hψ hC' u w)]
  simp_rw [← sub_mul]
  refine (norm_integral_le_of_norm_le (hi.const_mul ε) (ae_of_all _ fun x ↦ ?_)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul (h x) (norm_inner_le_norm _ _) (norm_nonneg _) hε
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle hε

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- A continuous function with compact support in `O` is a uniform limit of test functions. -/
private theorem exists_testFunction_norm_sub_le [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O : Opens E} {φ : E → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(O, ℝ), ∀ x, ‖φ x - ψ x‖ ≤ ε := by
  obtain ⟨χ, hχ1, hχ01⟩ := exists_testFunction_eq_one_on hφc hφO
  obtain ⟨g, hg, hgφ⟩ :=
    UniformContinuous.exists_contDiff_dist_le (hφc.uniformContinuous_of_continuous hφ) hε
  refine ⟨⟨fun x ↦ χ x * g x, χ.contDiff.mul hg, χ.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left).trans χ.tsupport_subset⟩, fun x ↦ ?_⟩
  have hx : φ x = χ x * φ x := by
    by_cases h : x ∈ tsupport φ
    · rw [hχ1 x h, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  change ‖φ x - χ x * g x‖ ≤ ε
  rw [hx, ← mul_sub, norm_mul, Real.norm_of_nonneg (hχ01 x).1]
  have h1 : ‖φ x - g x‖ ≤ ε := by
    rw [← dist_eq_norm, dist_comm]; exact (hgφ x).le
  calc χ x * ‖φ x - g x‖ ≤ 1 * ε := mul_le_mul (hχ01 x).2 h1 (norm_nonneg _) zero_le_one
    _ = ε := one_mul ε

/-- Convergence for test functions gives convergence for continuous functions with compact
support. -/
private theorem tendsto_of_forall_testFunction [FiniteDimensional ℝ E] {μ : Measure E}
    {O : Opens E} {u : ℕ → Lp E p (μ.restrict O)} {w : ℕ → Lp E q (μ.restrict O)}
    {u₀ : Lp E p (μ.restrict O)} {w₀ : Lp E q (μ.restrict O)} {M N : ℝ} (hM : ∀ k, ‖u k‖ ≤ M)
    (hN : ∀ k, ‖w k‖ ≤ N)
    (h : ∀ ψ : 𝓓(O, ℝ), Tendsto (fun k ↦ ∫ x in O, ψ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in O, ψ x * ⟪u₀ x, w₀ x⟫ ∂μ)))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
    Tendsto (fun k ↦ ∫ x in O, φ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in O, φ x * ⟪u₀ x, w₀ x⟫ ∂μ)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  rw [Metric.tendsto_atTop]
  intro ε hε
  set A := M * N + ‖u₀‖ * ‖w₀‖ + 1
  have hA : 0 < A := by positivity
  obtain ⟨ψ, hψ⟩ := exists_testFunction_norm_sub_le hφ hφc hφO
    (show 0 < ε / (2 * A) by positivity)
  obtain ⟨C', hC'⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (h ψ) (ε / 2) (half_pos hε)
  refine ⟨n, fun k hk ↦ ?_⟩
  have h1 := norm_integral_sub_le hφ ψ.continuous hC hC' hψ (u k) (w k)
  have h2 := norm_integral_sub_le hφ ψ.continuous hC hC' hψ u₀ w₀
  have h3 := hn k hk
  have h4 : ‖u k‖ * ‖w k‖ ≤ M * N := mul_le_mul (hM k) (hN k) (norm_nonneg _) hM0
  have h5 : ε / (2 * A) * (‖u k‖ * ‖w k‖) + ε / (2 * A) * (‖u₀‖ * ‖w₀‖) < ε / 2 := by
    rw [← mul_add]
    calc ε / (2 * A) * (‖u k‖ * ‖w k‖ + ‖u₀‖ * ‖w₀‖) < ε / (2 * A) * A :=
          mul_lt_mul_of_pos_left (by simp only [A]; linarith) (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq] at h3 ⊢
  rw [Real.norm_eq_abs, abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The div–curl lemma, given the operators. -/
private theorem div_curl_of_resolventPair [FiniteDimensional ℝ E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {O : Opens E} {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E}
    (hp2 : p ≠ ⊤) (hq2 : q ≠ ⊤) (P : ResolventPair μ p q b)
    {u : ℕ → Lp E p (μ.restrict O)} {w : ℕ → Lp E q (μ.restrict O)}
    {u₀ : Lp E p (μ.restrict O)} {w₀ : Lp E q (μ.restrict O)} (hu : WeakTendsto u u₀)
    (hw : WeakTendsto w w₀)
    (hdiv : IsCompact (closure (range fun k ↦ WkpDual.divergence μ O q p (w k))))
    (hcurl : ∀ i j, IsCompact (closure (range fun k ↦ WkpDual.curl μ O p q (b i) (b j) (u k))))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
    Tendsto (fun k ↦ ∫ x in O, φ x * ⟪u k x, w k x⟫ ∂μ) atTop
      (𝓝 (∫ x in O, φ x * ⟪u₀ x, w₀ x⟫ ∂μ)) := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_weakTendsto hu
  obtain ⟨N, hN⟩ := exists_norm_le_of_weakTendsto hw
  have h1 : Tendsto (fun k ↦ WkpDual.divergence μ O q p (w k)) atTop
      (𝓝 (WkpDual.divergence μ O q p w₀)) :=
    (hw.map (WkpDual.divergence μ O q p)).tendsto_of_isCompact_closure hdiv
  have h2 (i j) : Tendsto (fun k ↦ WkpDual.curl μ O p q (b i) (b j) (u k)) atTop
      (𝓝 (WkpDual.curl μ O p q (b i) (b j) u₀)) :=
    (hu.map (WkpDual.curl μ O p q (b i) (b j))).tendsto_of_isCompact_closure (hcurl i j)
  exact tendsto_of_forall_testFunction hM hN
    (fun ψ ↦ tendsto_of_resolventPair hp2 hq2 P hu hw h1 h2 ψ) hφ hφc hφO

end Density

/-! ### Gradients have zero curl -/

/-- **A weak gradient has zero curl**: if `u ∈ Lᵖ(Ω; E)` is the weak gradient of `f`, then
`∂_a ⟪c, u⟫ - ∂_c ⟪a, u⟫ = 0` in the dual of `W₀^{1,q}(Ω)`. -/
theorem WkpDual.curl_eq_zero_of_hasWeakFDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {O : Opens E} [ENNReal.HolderConjugate p q]
    {f : E → ℝ} {u : Lp E p (μ.restrict O)}
    (h : HasWeakFDeriv μ O f fun x ↦ innerSL ℝ (u x)) (a c : E) :
    WkpDual.curl μ O p q a c u = 0 := by
  have hu (a : E) : MemLp (fun x ↦ ⟪a, u x⟫) p (μ.restrict O) :=
    (innerSL ℝ a).comp_memLp' (Lp.memLp u)
  have hF : MemLp (fun x ↦ WkpDual.curlVector a c (u x)) p (μ.restrict O) :=
    (WkpDual.curlVector a c).comp_memLp' (Lp.memLp u)
  have hint (φ : 𝓓(O, ℝ)) (a c : E) :
      Integrable (fun x ↦ ⟪c, u x⟫ * fderiv ℝ φ x a) (μ.restrict O) := by
    have h1 : MemLp (H1Neg.testLineDeriv φ a) q (μ.restrict O) :=
      ((H1Neg.testLineDeriv φ a).continuous.memLp_of_hasCompactSupport
        (H1Neg.testLineDeriv φ a).hasCompactSupport)
    exact memLp_one_iff_integrable.1 ((hu c).smul h1)
  have hibp (φ : 𝓓(O, ℝ)) (a c : E) : ∫ x in O, ⟪c, u x⟫ * fderiv ℝ φ x a ∂μ =
      -∫ x in O, fderiv ℝ (fderiv ℝ φ) x c a * f x ∂μ := by
    have := (h.2 c).2.2 (H1Neg.testLineDeriv φ a)
    have e (x : E) : fderiv ℝ (H1Neg.testLineDeriv φ a) x c = fderiv ℝ (fderiv ℝ φ) x c a := by
      have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x
      change fderiv ℝ (fun y ↦ fderiv ℝ φ y a) x c = _
      rw [fderiv_clm_apply hd (differentiableAt_const a)]
      simp
    simp only [e, smul_eq_mul] at this
    rw [this, neg_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change _ = fderiv ℝ φ x a * ⟪u x, c⟫
    rw [real_inner_comm, mul_comm]
  have hdiv (φ : 𝓓(O, ℝ)) : ∫ x in O, fderiv ℝ φ x (WkpDual.curlVector a c (u x)) ∂μ =
      -∫ x in O, φ x * (0 : E → ℝ) x ∂μ := by
    have hsymm (x : E) : fderiv ℝ (fderiv ℝ φ) x c a = fderiv ℝ (fderiv ℝ φ) x a c :=
      (φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq c a
    simp only [WkpDual.curlVector_apply, map_sub, map_smul, smul_eq_mul, Pi.zero_apply, mul_zero,
      integral_zero, neg_zero]
    rw [integral_sub (hint φ a c) (hint φ c a), hibp, hibp]
    simp only [hsymm, sub_self]
  ext v
  rw [WkpDual.curl_apply, MemWkpZero.setIntegral_weakFDeriv_apply_eq_neg (p := q) (q := p)
    (mem_WkpZero_iff.1 v.property) hF MemLp.zero hdiv]
  simp

/-! ### The div–curl lemma -/

/-- **The div–curl lemma in `Lᵖ` and `L^q`** (Murat, Tartar). Let `Ω ⊆ ℝⁿ` be open, `1 < p, q`, `1/p
+ 1/q = 1`, `uₖ ⇀ u` weakly in `Lᵖ(Ω; ℝⁿ)` and `wₖ ⇀ w` weakly in `L^q(Ω; ℝⁿ)`. If `{div wₖ}` is
relatively compact in the dual `W^{-1,q}(Ω)` of `W₀^{1,p}(Ω)` and `{∂ᵢ uₖⱼ - ∂ⱼ uₖᵢ}` in the dual
`W^{-1,p}(Ω)` of `W₀^{1,q}(Ω)`, then `∫_Ω φ ⟪uₖ, wₖ⟫ → ∫_Ω φ ⟪u, w⟫` for every continuous `φ` with
compact support in `Ω`. -/
theorem div_curl_lemma_Lp [ENNReal.HolderConjugate p q]
    (hp1 : 1 < p) (hq1 : 1 < q)
    {u : ℕ → Lp 𝔼 p ((volume : Measure 𝔼).restrict (Ω : Set 𝔼))}
    {w : ℕ → Lp 𝔼 q ((volume : Measure 𝔼).restrict (Ω : Set 𝔼))}
    {u₀ : Lp 𝔼 p ((volume : Measure 𝔼).restrict (Ω : Set 𝔼))}
    {w₀ : Lp 𝔼 q ((volume : Measure 𝔼).restrict (Ω : Set 𝔼))}
    (hu : WeakTendsto u u₀) (hw : WeakTendsto w w₀)
    (hdiv : IsCompact (closure (range fun k ↦ WkpDual.divergence (volume : Measure 𝔼) Ω q p (w k))))
    (hcurl : ∀ i j, IsCompact (closure (range fun k ↦
      WkpDual.curl (volume : Measure 𝔼) Ω p q (𝕖 i) (𝕖 j) (u k))))
    {φ : 𝔼 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * ⟪u k x, w k x⟫) atTop
      (𝓝 (∫ x in Ω, φ x * ⟪u₀ x, w₀ x⟫)) := by
  obtain ⟨R, G, G', h1, h2⟩ := exists_resolvent (n := n) (p := p) (q := q) hp1 hq1
  have hp2 : p ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p q).2 hq1).ne
  have hq2 : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  exact div_curl_of_resolventPair hp2 hq2 ⟨R, G, G', h1, h2⟩ hu hw hdiv hcurl hφ hφc hφΩ

/-- **The div–curl lemma in `Lᵖ` and `L^q` for gradients.** Let `uₖ ⇀ u` weakly in `Lᵖ(Ω; ℝⁿ)` and
`wₖ ⇀ w` weakly in `L^q(Ω; ℝⁿ)`, where each `uₖ` is the weak gradient of a function `fₖ`, and let
`{div wₖ}` be relatively compact in `W^{-1,q}(Ω)`. Then `∫_Ω φ ⟪∇fₖ, wₖ⟫ → ∫_Ω φ ⟪u, w⟫` for every
continuous `φ` with compact support in `Ω`. -/
theorem div_curl_lemma_Lp_gradient [ENNReal.HolderConjugate p q]
    (hp1 : 1 < p) (hq1 : 1 < q) {f : ℕ → 𝔼 → ℝ}
    {u : ℕ → Lp 𝔼 p ((volume : Measure 𝔼).restrict (Ω : Set 𝔼))}
    {w : ℕ → Lp 𝔼 q ((volume : Measure 𝔼).restrict (Ω : Set 𝔼))}
    {u₀ : Lp 𝔼 p ((volume : Measure 𝔼).restrict (Ω : Set 𝔼))}
    {w₀ : Lp 𝔼 q ((volume : Measure 𝔼).restrict (Ω : Set 𝔼))}
    (hu : WeakTendsto u u₀) (hw : WeakTendsto w w₀)
    (hf : ∀ k, HasWeakFDeriv (volume : Measure 𝔼) Ω (f k) fun x ↦ innerSL ℝ (u k x))
    (hdiv : IsCompact (closure (range fun k ↦ WkpDual.divergence (volume : Measure 𝔼) Ω q p (w k))))
    {φ : 𝔼 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x in Ω, φ x * ⟪u k x, w k x⟫) atTop
      (𝓝 (∫ x in Ω, φ x * ⟪u₀ x, w₀ x⟫)) := by
  refine div_curl_lemma_Lp hp1 hq1 hu hw hdiv (fun i j ↦ ?_) hφ hφc hφΩ
  simp_rw [fun k ↦ WkpDual.curl_eq_zero_of_hasWeakFDeriv (q := q) (hf k) (𝕖 i) (𝕖 j)]
  simp

end PDEResLib

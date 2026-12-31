import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.WeakDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.IntegrationByParts
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.LpOperator
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Mikhlin.Symbols

/-!
# The resolvent of the Laplacian on `Lᵖ(ℝⁿ)`

Let `1 < p < ∞`, `c = (2π)⁻²` and `R = (1 - cΔ)⁻¹`, the Fourier multiplier with symbol
`(1 + |ξ|²)⁻¹`. By the Mikhlin multiplier theorem `R` and `Gᵥ = ∂ᵥ R` map `Lᵖ(ℝⁿ)` to
`W^{1,p}(ℝⁿ)`. This file states the result for real functions, in the form needed for the
`Lᵖ`–`L^q` div–curl lemma.

## Main results

* `PDEResLib.exists_resolvent`: for conjugate `p` and `q` there are bounded operators
  `R, Gᵢ : L^q → W^{1,q}` and `Gᵢ' : Lᵖ → W^{1,p}` with `g = R g - Σᵢ ∂ᵢ Gᵢ g` and
  `∫ f ∂ⱼ(Gᵢ g) = ∫ ∂ⱼ(Gᵢ' f) g`.

## Implementation notes

The operators `Gᵢ` of `exists_resolvent` are `c ∂ᵢ R`. The operators into `W^{1,p}` come from the
`Lᵖ` operators by the closed graph theorem.
-/

open MeasureTheory TopologicalSpace Filter SymbolClassZero Mikhlin
open scoped ENNReal SchwartzMap FourierTransform LineDeriv Real RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### The symbols -/

/-- The symbol `(1 + |ξ|²)⁻¹`. -/
private def resSymbol (ξ : 𝔼) : ℂ := (((1 + ‖ξ‖ ^ 2) ^ (-2 / 2 : ℝ) : ℝ) : ℂ)

/-- The symbol `⟪ξ, v⟫ (1 + |ξ|²)^{-1/2}`. -/
private def halfSymbol (v ξ : 𝔼) : ℂ := ((⟪ξ, v⟫ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

/-- The symbol `(1 + |ξ|²)^{-1/2}`. -/
private def besselSymbol (ξ : 𝔼) : ℂ := (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

/-- The symbol `⟪ξ, v⟫ (1 + |ξ|²)⁻¹`. -/
private def gradSymbol (v ξ : 𝔼) : ℂ := halfSymbol v ξ * besselSymbol ξ

/-- The symbol `⟪ξ, v⟫ ⟪ξ, w⟫ (1 + |ξ|²)⁻¹`. -/
private def hessSymbol (v w ξ : 𝔼) : ℂ := halfSymbol v ξ * halfSymbol w ξ

/-- `resSymbol` has temperate growth. -/
private theorem resSymbol_growth : (resSymbol (n := n)).HasTemperateGrowth :=
  hasTemperateGrowth_bessel_neg 2

/-- `besselSymbol` has temperate growth. -/
private theorem besselSymbol_growth : (besselSymbol (n := n)).HasTemperateGrowth :=
  hasTemperateGrowth_bessel_neg 1

/-- `halfSymbol v` has temperate growth. -/
private theorem halfSymbol_growth (v : 𝔼) : (halfSymbol v).HasTemperateGrowth :=
  hasTemperateGrowth_inner_mul_bessel v

/-- `gradSymbol v` has temperate growth. -/
private theorem gradSymbol_growth (v : 𝔼) : (gradSymbol v).HasTemperateGrowth :=
  (halfSymbol_growth v).mul besselSymbol_growth

/-- `hessSymbol v w` has temperate growth. -/
private theorem hessSymbol_growth (v w : 𝔼) : (hessSymbol v w).HasTemperateGrowth :=
  (halfSymbol_growth v).mul (halfSymbol_growth w)

/-- `(1 + |ξ|²)^{-1/2}` squared is `(1 + |ξ|²)⁻¹`. -/
private theorem besselSymbol_mul_self (ξ : 𝔼) : besselSymbol ξ * besselSymbol ξ = resSymbol ξ := by
  have h : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [besselSymbol, resSymbol, ← Complex.ofReal_mul, ← Real.rpow_add h]
  norm_num

/-- `⟪ξ, v⟫` times the symbol of the resolvent. -/
private theorem inner_mul_resSymbol (v ξ : 𝔼) : (⟪ξ, v⟫ : ℂ) * resSymbol ξ = gradSymbol v ξ := by
  rw [← besselSymbol_mul_self, gradSymbol, halfSymbol, besselSymbol]
  push_cast
  ring

/-- `⟪ξ, w⟫` times `gradSymbol v`. -/
private theorem inner_mul_gradSymbol (v w ξ : 𝔼) :
    (⟪ξ, w⟫ : ℂ) * gradSymbol v ξ = hessSymbol v w ξ := by
  rw [gradSymbol, hessSymbol, halfSymbol, halfSymbol, besselSymbol]
  push_cast
  ring

/-- `hessSymbol v w` is even. -/
private theorem hessSymbol_neg (v w ξ : 𝔼) : hessSymbol v w (-ξ) = hessSymbol v w ξ := by
  simp only [hessSymbol, halfSymbol, inner_neg_left, norm_neg]
  push_cast
  ring

/-- The symbols of the resolvent and of its second derivatives add up to `1`. -/
private theorem resSymbol_add_sum (ξ : 𝔼) :
    resSymbol ξ + ∑ i, hessSymbol (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i) ξ = 1 := by
  have h : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have h1 (i : Fin n) : hessSymbol (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i) ξ =
      ((⟪ξ, EuclideanSpace.basisFun (Fin n) ℝ i⟫ ^ 2 : ℝ) : ℂ) * resSymbol ξ := by
    rw [← besselSymbol_mul_self, hessSymbol, halfSymbol, besselSymbol]
    push_cast
    ring
  simp only [h1]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, OrthonormalBasis.sum_sq_inner_left, resSymbol]
  rw [show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, ← one_add_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne']

/-! ### Real and complex operators on a measure space -/

section Abstract

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)]

/-- The pairing of `Lᵖ` and `L^q` as a continuous bilinear map. -/
private theorem exists_pairing [ENNReal.HolderConjugate p q] :
    ∃ B : Lp ℂ p ν →L[ℂ] Lp ℂ q ν →L[ℂ] ℂ, ∀ a b, ∫ x, a x * b x ∂ν = B a b :=
  ⟨(ContinuousLinearMap.mul ℂ ℂ).lpPairing ν p q,
    fun a b ↦ ((ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral a b).symm⟩

/-- The real part of an operator on complex functions, applied to real functions. -/
private def reOp (T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν) : Lp ℝ p ν →L[ℝ] Lp ℝ p ν :=
  (Complex.reCLM.compLpL p ν).comp ((T.restrictScalars ℝ).comp (Complex.ofRealCLM.compLpL p ν))

/-- The complexification of a real function. -/
private def cplx (f : Lp ℝ p ν) : Lp ℂ p ν := Complex.ofRealCLM.compLpL p ν f

/-- `cplx f` is `f`, almost everywhere. -/
private theorem coeFn_cplx (f : Lp ℝ p ν) : cplx f =ᵐ[ν] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- `reOp T f` is the real part of `T f`, almost everywhere. -/
private theorem coeFn_reOp (T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν) (f : Lp ℝ p ν) :
    reOp T f =ᵐ[ν] fun x ↦ (T (cplx f) x).re :=
  Complex.reCLM.coeFn_compLpL _

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- The product of functions of `Lᵖ` and `L^q` is integrable. -/
private theorem integrable_mul_Lp [ENNReal.HolderConjugate p q] (a : Lp ℂ p ν) (b : Lp ℂ q ν) :
    Integrable (fun x ↦ a x * b x) ν :=
  memLp_one_iff_integrable.1 ((Lp.memLp a).smul (Lp.memLp b))

/-- Symmetry passes to the real operators. -/
private theorem integral_reOp_mul [ENNReal.HolderConjugate p q] {T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν}
    {T' : Lp ℂ q ν →L[ℂ] Lp ℂ q ν} (h : ∀ f g, ∫ x, T f x * g x ∂ν = ∫ x, f x * T' g x ∂ν)
    (f : Lp ℝ p ν) (g : Lp ℝ q ν) : ∫ x, reOp T f x * g x ∂ν = ∫ x, f x * reOp T' g x ∂ν := by
  have h1 := congrArg Complex.re (h (cplx f) (cplx g))
  rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_mul_Lp _ _),
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_mul_Lp _ _)] at h1
  refine Eq.trans (integral_congr_ae ?_) (h1.trans (integral_congr_ae ?_))
  · filter_upwards [coeFn_reOp T f, coeFn_cplx g] with x h2 h3
    rw [h2, h3, Complex.reCLM_apply, Complex.re_mul_ofReal]
  · filter_upwards [coeFn_reOp T' g, coeFn_cplx f] with x h2 h3
    rw [h2, h3, Complex.reCLM_apply, Complex.re_ofReal_mul]

/-- `f = Re (T₀ f) + Σᵢ Re (Tᵢ f)` if `T₀ + Σᵢ Tᵢ` is the identity. -/
private theorem eq_reOp_add_sum {ι : Type*} [Fintype ι] {T₀ : Lp ℂ p ν →L[ℂ] Lp ℂ p ν}
    {T : ι → Lp ℂ p ν →L[ℂ] Lp ℂ p ν} (h : ∀ f, f = T₀ f + ∑ i, T i f) (f : Lp ℝ p ν) :
    f = reOp T₀ f + ∑ i, reOp (T i) f := by
  have h1 : Complex.reCLM.compLpL p ν (cplx f) = f := by
    refine Lp.ext ?_
    filter_upwards [Complex.reCLM.coeFn_compLpL (cplx f), coeFn_cplx f] with x h2 h3
    rw [h2, h3, Complex.reCLM_apply, Complex.ofReal_re]
  have h2 := congrArg (Complex.reCLM.compLpL p ν) (h (cplx f))
  rw [h1, map_add, map_sum] at h2
  exact h2

/-- Symmetry of `T` implies symmetry of `-T`. -/
private theorem integral_neg_mul {T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν} {T' : Lp ℂ q ν →L[ℂ] Lp ℂ q ν}
    {f : Lp ℂ p ν} {g : Lp ℂ q ν} (h : ∫ x, T f x * g x ∂ν = ∫ x, f x * T' g x ∂ν) :
    ∫ x, (-T) f x * g x ∂ν = ∫ x, f x * (-T') g x ∂ν := by
  have h1 : ∫ x, (-T) f x * g x ∂ν = -∫ x, T f x * g x ∂ν := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (T f)] with x hx
    rw [neg_apply, hx, Pi.neg_apply, neg_mul]
  have h2 : ∫ x, f x * (-T') g x ∂ν = -∫ x, f x * T' g x ∂ν := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (T' g)] with x hx
    rw [neg_apply, hx, Pi.neg_apply, mul_neg]
  rw [h1, h2, h]

omit [Fact (1 ≤ p)] in
/-- A finite sum of linear images of functions of `Lᵖ` is in `Lᵖ`. -/
private theorem memLp_sum_clm {ι G : Type*} [Fintype ι] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ι → ℝ →L[ℝ] G) {h : ι → α → ℝ} (hh : ∀ i, MemLp (h i) p ν) :
    MemLp (fun x ↦ ∑ i, L i (h i x)) p ν :=
  memLp_finsetSum _ fun i _ ↦ (L i).comp_memLp' (hh i)

end Abstract

/-! ### Complex operators -/

section Complex

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- The three symbols are `Lᵖ` multipliers. -/
private theorem exists_multipliers (hn : 0 < n) (hp1 : 1 < p) (hp2 : p ≠ ⊤) :
    (∃ C, IsLpMultiplier p (resSymbol (n := n)) C) ∧
      (∀ v : 𝔼, ∃ C, IsLpMultiplier p (gradSymbol v) C) ∧
      ∀ v w : 𝔼, ∃ C, IsLpMultiplier p (hessSymbol v w) C := by
  have key {m : 𝔼 → ℂ} (hm : m.HasTemperateGrowth) (h : ∃ A, IsSymbolZero (n + 2) A m) :
      ∃ C, IsLpMultiplier p m C := by
    obtain ⟨A, hA⟩ := h
    obtain ⟨C, -, hC⟩ := exists_isLpMultiplier hn hp1 hp2 A
    exact ⟨C, hC m (fun w _ ↦ hm.1.contDiffAt) hA⟩
  refine ⟨key resSymbol_growth (isSymbolZero_bessel_neg zero_le_two _), fun v ↦ ?_, fun v w ↦ ?_⟩
  · obtain ⟨A, hA⟩ := isSymbolZero_inner_mul_bessel v (n + 2)
    obtain ⟨B, hB⟩ := isSymbolZero_bessel_neg (V := 𝔼) zero_le_one (n + 2)
    exact key (gradSymbol_growth v) ⟨_, hA.mul hB⟩
  · obtain ⟨A, hA⟩ := isSymbolZero_inner_mul_bessel v (n + 2)
    obtain ⟨B, hB⟩ := isSymbolZero_inner_mul_bessel w (n + 2)
    exact key (hessSymbol_growth v w) ⟨_, hA.mul hB⟩

/-- If `⟪ξ, v⟫ m = m'`, then `∂ᵥ (m(D) f) = 2πi m'(D) f` weakly. -/
private theorem hasWeakLineDeriv_lpCLM {m m' : 𝔼 → ℂ} {C C' : ℝ} (h : IsLpMultiplier p m C)
    (h' : IsLpMultiplier p m' C') (hp2 : p ≠ ⊤) (hm : m.HasTemperateGrowth)
    (hm' : m'.HasTemperateGrowth) (v : 𝔼) (e : ∀ ξ, (⟪ξ, v⟫ : ℂ) * m ξ = m' ξ)
    (f : Lp ℂ p (volume : Measure 𝔼)) :
    HasWeakLineDeriv volume ⊤ (h.lpCLM f) v ((2 * π * Complex.I : ℂ) • h'.lpCLM f :
      Lp ℂ p (volume : Measure 𝔼)) := by
  rw [hasWeakLineDeriv_coeFn_iff_lineDerivOp, h.coe_lpCLM hp2 hm,
    TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hm (by fun_prop)]
  have e' : (m * fun ξ : 𝔼 ↦ ((⟪ξ, v⟫ : ℝ) : ℂ)) = m' := by
    funext ξ
    rw [Pi.mul_apply, mul_comm, e]
  rw [e', ← h'.coe_lpCLM hp2 hm', ← Lp.toTemperedDistributionCLM_apply,
    ← Lp.toTemperedDistributionCLM_apply, map_smul]

/-- An even symbol gives a symmetric operator, on Schwartz functions. -/
private theorem fourier_smulLeft_fourierInv {m : 𝔼 → ℂ} (hm : m.HasTemperateGrowth)
    (he : ∀ ξ, m (-ξ) = m ξ) (u : 𝓢(𝔼, ℂ)) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ m (𝓕⁻ u)) = SchwartzMap.fourierMultiplierCLM ℂ m u := by
  ext x
  rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
    Real.fourier_eq, Real.fourierInv_eq, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hm, SchwartzMap.smulLeftCLM_apply_apply hm, he,
    SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
    inner_neg_left, neg_neg]

/-- Two functionals on `L^q` that agree on Schwartz functions are equal. -/
private theorem ext_schwartz {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq2 : q ≠ ⊤)
    {L₁ L₂ : Lp ℂ q (volume : Measure 𝔼) →L[ℂ] ℂ}
    (h : ∀ G : 𝓢(𝔼, ℂ), L₁ (G.toLp q) = L₂ (G.toLp q)) (g : Lp ℂ q (volume : Measure 𝔼)) :
    L₁ g = L₂ g := by
  have h1 : DenseRange fun G : 𝓢(𝔼, ℂ) ↦ G.toLp q (volume : Measure 𝔼) :=
    IsLpMultiplier.denseRange_toLp hq2
  exact congrFun (h1.equalizer L₁.continuous L₂.continuous (funext h)) g

/-- The symmetry of an even multiplier, tested with a Schwartz function. -/
private theorem integral_lpCLM_mul_schwartz {q : ℝ≥0∞} [Fact (1 ≤ q)] {m : 𝔼 → ℂ} {C C' : ℝ}
    (h : IsLpMultiplier p m C) (h' : IsLpMultiplier q m C') (hp2 : p ≠ ⊤) (hq2 : q ≠ ⊤)
    (hm : m.HasTemperateGrowth) (he : ∀ ξ, m (-ξ) = m ξ) (f : Lp ℂ p (volume : Measure 𝔼))
    (G : 𝓢(𝔼, ℂ)) :
    ∫ x, h.lpCLM f x * G.toLp q (volume : Measure 𝔼) x =
      ∫ x, f x * h'.lpCLM (G.toLp q (volume : Measure 𝔼)) x := by
  have h1 := congrArg (fun T : 𝓢'(𝔼, ℂ) ↦ T G) (h.coe_lpCLM hp2 hm f)
  simp only [TemperedDistribution.fourierMultiplierCLM_apply_apply, Lp.toTemperedDistribution_apply,
    fourier_smulLeft_fourierInv hm he] at h1
  rw [h'.lpCLM_toLp hq2]
  calc ∫ x, h.lpCLM f x * G.toLp q (volume : Measure 𝔼) x = ∫ x, G x • h.lpCLM f x := by
        refine integral_congr_ae ?_
        filter_upwards [G.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'] with x hx
        rw [hx, smul_eq_mul, mul_comm]
    _ = _ := h1
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [(h'.memLp G).coeFn_toLp] with x hx
        rw [hx, smul_eq_mul, mul_comm, FourierMultiplierL2ND.coe_fourierMultiplierCLM hm]

/-- **Symmetry** of the multiplier of an even symbol: `∫ (m(D) f) g = ∫ f (m(D) g)` for `f ∈ Lᵖ`,
`g ∈ L^q`. -/
private theorem integral_lpCLM_mul {q : ℝ≥0∞} [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {m : 𝔼 → ℂ} {C C' : ℝ} (h : IsLpMultiplier p m C) (h' : IsLpMultiplier q m C') (hp2 : p ≠ ⊤)
    (hq2 : q ≠ ⊤) (hm : m.HasTemperateGrowth) (he : ∀ ξ, m (-ξ) = m ξ)
    (f : Lp ℂ p (volume : Measure 𝔼)) (g : Lp ℂ q (volume : Measure 𝔼)) :
    ∫ x, h.lpCLM f x * g x = ∫ x, f x * h'.lpCLM g x := by
  obtain ⟨B, hB⟩ := exists_pairing (ν := (volume : Measure 𝔼)) (p := p) (q := q)
  rw [hB, hB]
  refine ext_schwartz hq2 (L₁ := B (h.lpCLM f)) (L₂ := (B f).comp h'.lpCLM) (fun G ↦ ?_) g
  rw [ContinuousLinearMap.comp_apply, ← hB, ← hB]
  exact integral_lpCLM_mul_schwartz h h' hp2 hq2 hm he f G

/-- `f = m₀(D) f + Σᵢ mᵢ(D) f` if `m₀ + Σᵢ mᵢ = 1`. -/
private theorem eq_lpCLM_add_sum {ι : Type*} [Fintype ι] {m₀ : 𝔼 → ℂ} {m : ι → 𝔼 → ℂ} {C₀ : ℝ}
    {C : ι → ℝ} (h₀ : IsLpMultiplier p m₀ C₀) (h : ∀ i, IsLpMultiplier p (m i) (C i))
    (hp2 : p ≠ ⊤) (hm₀ : m₀.HasTemperateGrowth) (hm : ∀ i, (m i).HasTemperateGrowth)
    (e : ∀ ξ, m₀ ξ + ∑ i, m i ξ = 1) (f : Lp ℂ p (volume : Measure 𝔼)) :
    f = h₀.lpCLM f + ∑ i, (h i).lpCLM f := by
  have hinj := LinearMap.ker_eq_bot.1
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure 𝔼)) (p := p))
  refine hinj ?_
  simp only [ContinuousLinearMap.coe_coe, map_add, map_sum, Lp.toTemperedDistributionCLM_apply,
    h₀.coe_lpCLM hp2 hm₀, fun i ↦ (h i).coe_lpCLM hp2 (hm i)]
  have h1 : (fun _ : 𝔼 ↦ (1 : ℂ)) = fun ξ ↦ ∑ i : Option ι, (i.elim m₀ m) ξ := by
    funext ξ
    rw [Fintype.sum_option]
    exact (e ξ).symm
  have h2 := TemperedDistribution.fourierMultiplierCLM_sum (F := ℂ) (s := Finset.univ)
    (g := fun i : Option ι ↦ i.elim m₀ m) fun i _ ↦ by cases i <;> simp [hm₀, hm]
  rw [← h1, TemperedDistribution.fourierMultiplierCLM_const, one_smul] at h2
  have h3 := congrArg (fun T ↦ T (f : 𝓢'(𝔼, ℂ))) h2
  simpa [Fintype.sum_option] using h3

end Complex

/-! ### Real operators -/

section Real

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Weak derivatives pass to the real operators. -/
private theorem hasWeakLineDeriv_reOp
    {T T' : Lp ℂ p (volume : Measure 𝔼) →L[ℂ] Lp ℂ p (volume : Measure 𝔼)} {v : 𝔼}
    (h : ∀ f, HasWeakLineDeriv volume ⊤ (T f) v (T' f)) (f : Lp ℝ p (volume : Measure 𝔼)) :
    HasWeakLineDeriv volume ⊤ (reOp T f) v (reOp T' f) := by
  refine ((h (cplx f)).continuousLinearMap_comp Complex.reCLM).congr_ae ?_ ?_
  · exact ae_restrict_of_ae (coeFn_reOp T f).symm
  · exact ae_restrict_of_ae (coeFn_reOp T' f).symm

/-- The covector field with components `h i`. -/
private def covec (h : Fin n → 𝔼 → ℝ) (x : 𝔼) : 𝔼 →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ
    (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i))) (h i x)

/-- The components of `covec h`. -/
private theorem covec_apply (h : Fin n → 𝔼 → ℝ) (x : 𝔼) (i : Fin n) :
    covec h x (EuclideanSpace.basisFun (Fin n) ℝ i) = h i x := by
  simp only [covec, _root_.sum_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, OrthonormalBasis.inner_eq_ite]
  simp

omit [Fact (1 ≤ p)] in
/-- `covec h` is in `Lᵖ` if the components are. -/
private theorem memLp_covec {h : Fin n → 𝔼 → ℝ} (hh : ∀ i, MemLp (h i) p volume) :
    MemLp (covec h) p volume :=
  memLp_sum_clm (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ
    (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i))) hh

/-- A function of `Lᵖ(ℝⁿ)` with weak partial derivatives in `Lᵖ(ℝⁿ)` has a weak differential. -/
private theorem hasWeakFDeriv_covec {g : 𝔼 → ℝ} {h : Fin n → 𝔼 → ℝ} (hg : MemLp g p volume)
    (hh : ∀ i, MemLp (h i) p volume)
    (hd : ∀ i, HasWeakLineDeriv volume ⊤ g (EuclideanSpace.basisFun (Fin n) ℝ i) (h i)) :
    HasWeakFDeriv volume ⊤ g (covec h) := by
  refine (hasWeakFDeriv_iff_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).2
    ⟨(hg.locallyIntegrable Fact.out).locallyIntegrableOn _,
      ((memLp_covec hh).locallyIntegrable Fact.out).locallyIntegrableOn _, fun i ↦ ?_⟩
  simpa only [OrthonormalBasis.coe_toBasis, covec_apply] using hd i

/-- A function of `Lᵖ(ℝⁿ)` with weak partial derivatives in `Lᵖ(ℝⁿ)` is in `W^{1,p}(ℝⁿ)`. -/
private theorem memWkp_of_hasWeakLineDeriv {g : 𝔼 → ℝ} {h : Fin n → 𝔼 → ℝ} (hg : MemLp g p volume)
    (hh : ∀ i, MemLp (h i) p volume)
    (hd : ∀ i, HasWeakLineDeriv volume ⊤ g (EuclideanSpace.basisFun (Fin n) ℝ i) (h i)) :
    MemWkp volume ⊤ p 1 g :=
  memWkp_one_iff.2 ⟨hg.restrict _, covec h, hasWeakFDeriv_covec hg hh hd,
    (memLp_covec hh).restrict _⟩

/-- The components of the weak differential. -/
private theorem weakFDeriv_basis_ae_eq {g : 𝔼 → ℝ} {h : Fin n → 𝔼 → ℝ} (hg : MemLp g p volume)
    (hh : ∀ i, MemLp (h i) p volume)
    (hd : ∀ i, HasWeakLineDeriv volume ⊤ g (EuclideanSpace.basisFun (Fin n) ℝ i) (h i))
    (i : Fin n) :
    (fun x ↦ weakFDeriv volume ⊤ g x (EuclideanSpace.basisFun (Fin n) ℝ i)) =ᵐ[volume] h i := by
  have h1 := (hasWeakFDeriv_covec hg hh hd).weakFDeriv_ae_eq
  rw [Opens.coe_top, Measure.restrict_univ] at h1
  filter_upwards [h1] with x hx
  rw [hx, covec_apply]

/-- Almost everywhere on the open set `⊤` is almost everywhere. -/
private theorem ae_of_ae_top {P : 𝔼 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure 𝔼).restrict ((⊤ : Opens 𝔼) : Set 𝔼), P x) : ∀ᵐ x, P x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

/-- Convergence in measure on the open set `⊤` is convergence in measure. -/
private theorem tendstoInMeasure_of_top {f : ℕ → 𝔼 → ℝ} {g : 𝔼 → ℝ}
    (h : TendstoInMeasure ((volume : Measure 𝔼).restrict ((⊤ : Opens 𝔼) : Set 𝔼)) f atTop g) :
    TendstoInMeasure volume f atTop g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

/-- An operator on `Lᵖ(ℝⁿ)` with values in `W^{1,p}(ℝⁿ)` is bounded into `W^{1,p}(ℝⁿ)`, by the
closed graph theorem. -/
private theorem exists_clm_wkp (A : Lp ℝ p (volume : Measure 𝔼) →L[ℝ] Lp ℝ p (volume : Measure 𝔼))
    (hA : ∀ f, MemWkp volume (⊤ : Opens 𝔼) p 1 (A f)) :
    ∃ B : Lp ℝ p (volume : Measure 𝔼) →L[ℝ] WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ,
      ∀ f, (B f : 𝔼 → ℝ) =ᵐ[volume] A f := by
  have hcoe (f) : (WkpSpace.ofMemWkp (hA f) : 𝔼 → ℝ) =ᵐ[volume] A f := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using WkpSpace.coeFn_ofMemWkp (hA f)
  have hext {u v : WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ} (h : (u : 𝔼 → ℝ) =ᵐ[volume] v) : u = v :=
    WkpSpace.ext (Lp.ext (ae_restrict_of_ae h))
  have hadd (u v : WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ) :
      ((u + v : WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ) : 𝔼 → ℝ) =ᵐ[volume] fun x ↦ u x + v x :=
    ae_of_ae_top (Lp.coeFn_add u.toLp v.toLp)
  have hsmul (c : ℝ) (u : WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ) :
      ((c • u : WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ) : 𝔼 → ℝ) =ᵐ[volume] fun x ↦ c * u x :=
    ae_of_ae_top (Lp.coeFn_smul c u.toLp)
  let B₀ : Lp ℝ p (volume : Measure 𝔼) →ₗ[ℝ] WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ :=
    { toFun := fun f ↦ WkpSpace.ofMemWkp (hA f)
      map_add' := fun f g ↦ by
        refine hext ?_
        filter_upwards [hcoe (f + g), hcoe f, hcoe g, hadd (WkpSpace.ofMemWkp (hA f))
          (WkpSpace.ofMemWkp (hA g)), Lp.coeFn_add (A f) (A g)] with x h1 h2 h3 h4 h5
        rw [h1, h4, h2, h3, map_add, h5, Pi.add_apply]
      map_smul' := fun c f ↦ by
        refine hext ?_
        filter_upwards [hcoe (c • f), hcoe f, hsmul c (WkpSpace.ofMemWkp (hA f)),
          Lp.coeFn_smul c (A f)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, h2, map_smul, h4, Pi.smul_apply, smul_eq_mul] }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := B₀) fun u f w hu hw ↦ ?_, hcoe⟩
  have h1 : TendstoInMeasure volume (fun k ↦ (A (u k) : 𝔼 → ℝ)) atTop (A f) :=
    tendstoInMeasure_of_tendsto_Lp ((A.continuous.tendsto f).comp hu)
  have h2 : TendstoInMeasure (volume.restrict ((⊤ : Opens 𝔼) : Set 𝔼))
      (fun k ↦ (B₀ (u k) : 𝔼 → ℝ)) atTop w :=
    tendstoInMeasure_of_tendsto_Lp
      (((WkpSpace.toLpCLM ℝ volume (⊤ : Opens 𝔼) p 1 ℝ).continuous.tendsto w).comp hw)
  have h3 := (tendstoInMeasure_of_top h2).congr (fun k ↦ hcoe (u k)) (EventuallyEq.refl _ _)
  exact hext ((tendstoInMeasure_ae_unique h3 h1).trans (hcoe f).symm)

/-- If `∂ᵥ (T f) = c T' f`, then `∂ᵥ (-c⁻¹ T f) = -T' f`. -/
private theorem hasWeakLineDeriv_neg_inv_smul {c : ℂ} (hc : c ≠ 0)
    {T T' : Lp ℂ p (volume : Measure 𝔼) →L[ℂ] Lp ℂ p (volume : Measure 𝔼)} {v : 𝔼}
    (h : ∀ g, HasWeakLineDeriv volume ⊤ (T g) v (c • T' g : Lp ℂ p (volume : Measure 𝔼)))
    (g : Lp ℂ p (volume : Measure 𝔼)) :
    HasWeakLineDeriv volume ⊤ (((-c⁻¹) • T) g) v ((-T') g) := by
  refine ((h g).const_smul (-c⁻¹)).congr_ae ?_ ?_
  · refine ae_restrict_of_ae ?_
    filter_upwards [Lp.coeFn_smul (-c⁻¹) (T g)] with x hx
    rw [smul_apply, hx]
  · refine ae_restrict_of_ae ?_
    filter_upwards [Lp.coeFn_smul c (T' g), Lp.coeFn_neg (T' g)] with x hx hx'
    rw [neg_apply, hx', Pi.smul_apply, hx, Pi.neg_apply, Pi.smul_apply, smul_smul, neg_mul,
      inv_mul_cancel₀ hc, neg_one_smul]

local notation "𝕖" => EuclideanSpace.basisFun (Fin n) ℝ

/-- The operators `R` and `Gᵢ` for one exponent. The components of `D Gᵢ` are given by the
multipliers `hessSymbol`. -/
private theorem exists_ops {C₀ : ℝ} {C₁ : Fin n → ℝ} {C₂ : Fin n → Fin n → ℝ} (hp2 : p ≠ ⊤)
    (h₀ : IsLpMultiplier p (resSymbol (n := n)) C₀)
    (h₁ : ∀ i, IsLpMultiplier p (gradSymbol (𝕖 i)) (C₁ i))
    (h₂ : ∀ i j, IsLpMultiplier p (hessSymbol (𝕖 i) (𝕖 j)) (C₂ i j)) :
    ∃ (R : Lp ℝ p (volume : Measure 𝔼) →L[ℝ] WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ)
      (G : Fin n → Lp ℝ p (volume : Measure 𝔼) →L[ℝ] WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ),
      (∀ f, ∀ᵐ x, f x = R f x - ∑ i, weakFDeriv volume ⊤ (G i f) x (𝕖 i)) ∧
      ∀ i j f, (fun x ↦ weakFDeriv volume ⊤ (G i f) x (𝕖 j)) =ᵐ[volume]
        reOp (-(h₂ i j).lpCLM) f := by
  have hc : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  -- the weak derivatives
  have hR (f : Lp ℝ p (volume : Measure 𝔼)) (j) := hasWeakLineDeriv_reOp (T := h₀.lpCLM)
    (T' := (2 * π * Complex.I : ℂ) • (h₁ j).lpCLM) (v := 𝕖 j)
    (hasWeakLineDeriv_lpCLM h₀ (h₁ j) hp2 resSymbol_growth (gradSymbol_growth _) (𝕖 j)
      (inner_mul_resSymbol _)) f
  have hG (f : Lp ℝ p (volume : Measure 𝔼)) (i j) := hasWeakLineDeriv_reOp
    (T := (-(2 * π * Complex.I : ℂ)⁻¹) • (h₁ i).lpCLM) (T' := -(h₂ i j).lpCLM) (v := 𝕖 j)
    (hasWeakLineDeriv_neg_inv_smul hc (hasWeakLineDeriv_lpCLM (h₁ i) (h₂ i j) hp2
      (gradSymbol_growth _) (hessSymbol_growth _ _) (𝕖 j) (inner_mul_gradSymbol _ _))) f
  obtain ⟨R, hR'⟩ := exists_clm_wkp (reOp h₀.lpCLM) fun f ↦
    memWkp_of_hasWeakLineDeriv (Lp.memLp _) (fun j ↦ Lp.memLp _) (hR f)
  choose G hG' using fun i ↦ exists_clm_wkp (reOp ((-(2 * π * Complex.I : ℂ)⁻¹) • (h₁ i).lpCLM))
    fun f ↦ memWkp_of_hasWeakLineDeriv (Lp.memLp _) (fun j ↦ Lp.memLp _) (hG f i)
  have hD (i j) (f : Lp ℝ p (volume : Measure 𝔼)) :
      (fun x ↦ weakFDeriv volume ⊤ (G i f) x (𝕖 j)) =ᵐ[volume] reOp (-(h₂ i j).lpCLM) f := by
    have h1 := ae_of_ae_top (weakFDeriv_congr_ae (μ := volume) (Ω := ⊤)
      (ae_restrict_of_ae (hG' i f)))
    filter_upwards [h1, weakFDeriv_basis_ae_eq (Lp.memLp _) (fun j ↦ Lp.memLp _) (hG f i) j]
      with x h2 h3
    rw [h2, h3]
  refine ⟨R, G, fun f ↦ ?_, hD⟩
  have h5 := eq_reOp_add_sum (T₀ := h₀.lpCLM) (T := fun i ↦ (h₂ i i).lpCLM)
    (eq_lpCLM_add_sum h₀ (fun i ↦ h₂ i i) hp2 resSymbol_growth (fun i ↦ hessSymbol_growth _ _)
      resSymbol_add_sum) f
  have h6 : (f : 𝔼 → ℝ) =ᵐ[volume] fun x ↦ reOp h₀.lpCLM f x +
      ∑ i, reOp (h₂ i i).lpCLM f x := by
    conv_lhs => rw [h5]
    filter_upwards [Lp.coeFn_add (reOp h₀.lpCLM f) (∑ i, reOp (h₂ i i).lpCLM f),
      Lp.coeFn_finsetSum Finset.univ fun i ↦ reOp (h₂ i i).lpCLM f] with x h7 h8
    rw [h7, Pi.add_apply, h8, Finset.sum_apply]
  have h9 (i) : ∀ᵐ x, reOp (-(h₂ i i).lpCLM) f x = -reOp (h₂ i i).lpCLM f x := by
    have h10 : reOp (-(h₂ i i).lpCLM) f = -reOp (h₂ i i).lpCLM f := by
      simp [reOp]
    rw [h10]
    exact Lp.coeFn_neg _
  filter_upwards [h6, hR' f, ae_all_iff.2 fun i ↦ hD i i f, ae_all_iff.2 h9] with x h7 h8 h10 h11
  simp only [h10, h11]
  rw [h7, h8, Finset.sum_neg_distrib, sub_neg_eq_add]

end Real

/-! ### The statement -/

local notation "𝕖" => EuclideanSpace.basisFun (Fin n) ℝ

/-- **The resolvent of the Laplacian on `Lᵖ(ℝⁿ)`**, `1 < p < ∞`, `1/p + 1/q = 1`: there are bounded
operators `R, Gᵢ : L^q → W^{1,q}` and `Gᵢ' : Lᵖ → W^{1,p}` such that `g = R g - Σᵢ ∂ᵢ Gᵢ g` for
`g ∈ L^q` and `∫ f ∂ⱼ(Gᵢ g) = ∫ ∂ⱼ(Gᵢ' f) g` for `f ∈ Lᵖ`. (`R` is the resolvent and `Gᵢ` is a
multiple of `∂ᵢ R`.) -/
theorem exists_resolvent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp1 : 1 < p) (hq1 : 1 < q) :
    ∃ (R : Lp ℝ q (volume : Measure 𝔼) →L[ℝ] WkpSpace volume (⊤ : Opens 𝔼) q 1 ℝ)
      (G : Fin n → Lp ℝ q (volume : Measure 𝔼) →L[ℝ] WkpSpace volume (⊤ : Opens 𝔼) q 1 ℝ)
      (G' : Fin n → Lp ℝ p (volume : Measure 𝔼) →L[ℝ] WkpSpace volume (⊤ : Opens 𝔼) p 1 ℝ),
      (∀ g, ∀ᵐ x, g x = R g x - ∑ i, weakFDeriv volume ⊤ (G i g) x (𝕖 i)) ∧
      ∀ i j f g, ∫ x, f x * weakFDeriv volume ⊤ (G i g) x (𝕖 j) =
        ∫ x, weakFDeriv volume ⊤ (G' i f) x (𝕖 j) * g x := by
  have hp2 : p ≠ ⊤ := by
    rintro rfl
    have h := ENNReal.HolderConjugate.inv_add_inv_eq_one ⊤ q
    rw [ENNReal.inv_top, zero_add, ENNReal.inv_eq_one] at h
    exact hq1.ne' h
  have hq2 : q ≠ ⊤ := by
    rintro rfl
    have h := ENNReal.HolderConjugate.inv_add_inv_eq_one p ⊤
    rw [ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at h
    exact hp1.ne' h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨R, hR⟩ := exists_clm_wkp (ContinuousLinearMap.id ℝ (Lp ℝ q
      (volume : Measure (EuclideanSpace ℝ (Fin 0))))) fun f ↦
        memWkp_of_hasWeakLineDeriv (Lp.memLp _) (h := fun i ↦ i.elim0) (fun i ↦ i.elim0)
          fun i ↦ i.elim0
    refine ⟨R, fun i ↦ i.elim0, fun i ↦ i.elim0, fun g ↦ ?_, fun i ↦ i.elim0⟩
    filter_upwards [hR g] with x hx
    simp [hx]
  · obtain ⟨⟨_, h₀⟩, h₁, h₂⟩ := exists_multipliers (n := n) hn hq1 hq2
    obtain ⟨⟨_, h₀'⟩, h₁', h₂'⟩ := exists_multipliers (n := n) hn hp1 hp2
    choose _ h₁ using fun i ↦ h₁ (𝕖 i)
    choose _ h₂ using fun i j ↦ h₂ (𝕖 i) (𝕖 j)
    choose _ h₁' using fun i ↦ h₁' (𝕖 i)
    choose _ h₂' using fun i j ↦ h₂' (𝕖 i) (𝕖 j)
    obtain ⟨R, G, hRG, hG⟩ := exists_ops hq2 h₀ h₁ h₂
    obtain ⟨-, G', -, hG'⟩ := exists_ops hp2 h₀' h₁' h₂'
    refine ⟨R, G, G', hRG, fun i j f g ↦ ?_⟩
    have hs := integral_reOp_mul (T := -(h₂' i j).lpCLM) (T' := -(h₂ i j).lpCLM) (fun f g ↦ ?_) f g
    · refine Eq.trans (integral_congr_ae ?_) (hs.symm.trans (integral_congr_ae ?_))
      · filter_upwards [hG i j g] with x hx
        rw [hx]
      · filter_upwards [hG' i j f] with x hx
        rw [hx]
    · exact integral_neg_mul (integral_lpCLM_mul (h₂' i j) (h₂ i j) hp2 hq2
        (hessSymbol_growth _ _) (hessSymbol_neg _ _) f g)

end PDEResLib

import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Operators.Tempered
import Mathlib.Analysis.Distribution.Sobolev

/-!
# Examples of pseudodifferential operators

Fourier multipliers and differential operators are pseudodifferential operators. This file proves
that the operators `Op(a)` agree with the operators of Mathlib in these cases.

## Main definitions

* `diffOpSymbol s v c`: the symbol `∑ⱼ (2πi)^{kⱼ} ⟪v_{j,1}, ξ⟫ ⋯ ⟪v_{j,kⱼ}, ξ⟫ cⱼ(x)` of the
  differential operator `∑ⱼ cⱼ(x) ∂^{vⱼ}`.

## Main results

* `pseudodiffOp_scalarSymbol_snd`, `pseudodiffOpDistrib_scalarSymbol_snd`: for a scalar symbol
  `p(ξ)` the operator `Op(p)` is the Fourier multiplier with the function `p`.
* `pseudodiffOpDistrib_bracket_rpow`: `Op(⟨ξ⟩^s)` is the Bessel potential operator of order `s`.
* `pseudodiffOp_diffOpSymbol`, `pseudodiffOpDistrib_diffOpSymbol`: **differential operators** are
  pseudodifferential operators.
-/

open MeasureTheory LineDeriv
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace Real

noncomputable section

namespace PDEResLib

variable {κ E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {ρ δ m : ℝ} {p : E → ℂ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Fourier multipliers -/

/-- The operator with the symbol `p(ξ) c(x)` is the Fourier multiplier with `p`, followed by the
multiplication by `c`. -/
theorem pseudodiffOp_smul_apply [CompleteSpace F] [CompleteSpace G] {c : E → F →L[ℂ] G}
    (hp : p.HasTemperateGrowth) (h : IsSymbol ρ δ m fun z : E × E ↦ p z.2 • c z.1) (f : 𝓢(E, F))
    (x : E) :
    pseudodiffOp (fun z : E × E ↦ p z.2 • c z.1) f x
      = c x (SchwartzMap.fourierMultiplierCLM F p f x) := by
  let g : 𝓢(E, F) := SchwartzMap.smulLeftCLM F p (𝓕 f)
  have hg (ξ : E) : g ξ = p ξ • 𝓕 f ξ := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hp, SchwartzMap.fourier_coe]
  have hint : Integrable fun ξ ↦ (𝐞 ⟪ξ, x⟫ : ℂ) • g ξ :=
    (Real.fourierIntegral_convergent_iff (-x)).2 g.integrable |>.congr
      (.of_forall fun ξ ↦ by simp [Circle.smul_def])
  rw [pseudodiffOp_apply h, SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq]
  refine Eq.trans ?_ ((c x).integral_comp_comm hint)
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  change (𝐞 ⟪x, ξ⟫ : ℂ) • (p ξ • c x) (𝓕 f ξ) = c x ((𝐞 ⟪ξ, x⟫ : ℂ) • g ξ)
  rw [hg, map_smul, map_smul, smul_apply, real_inner_comm]

/-- For a scalar symbol `p(ξ)` the operator `Op(p)` is the Fourier multiplier with `p`. -/
theorem pseudodiffOp_scalarSymbol_snd [CompleteSpace F]
    (hp : IsSymbol ρ δ m fun z : E × E ↦ p z.2) (hp' : p.HasTemperateGrowth) :
    pseudodiffOp (scalarSymbol F fun z : E × E ↦ p z.2) = SchwartzMap.fourierMultiplierCLM F p := by
  ext f x
  exact pseudodiffOp_smul_apply (c := fun _ ↦ ContinuousLinearMap.id ℂ F) hp' hp.scalarSymbol f x

/-- For a scalar symbol `p(ξ)` the operator `Op(p)` on tempered distributions is the Fourier
multiplier with `p`. -/
theorem pseudodiffOpDistrib_scalarSymbol_snd [CompleteSpace F] [FiniteDimensional ℂ F]
    (hp : IsSymbol 1 0 m fun z : E × E ↦ p z.2) (hp' : p.HasTemperateGrowth) :
    pseudodiffOpDistrib (scalarSymbol F fun z : E × E ↦ p z.2)
      = TemperedDistribution.fourierMultiplierCLM F p :=
  temperedDistribution_clm_ext fun f ↦ by
    rw [pseudodiffOpDistrib_coe hp.scalarSymbol, pseudodiffOp_scalarSymbol_snd hp hp',
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hp']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function `⟨ξ⟩^s`, with complex values, is a symbol of order `s`. -/
theorem isSymbol_ofReal_bracket_rpow (s : ℝ) :
    IsSymbol 1 0 s fun z : E × E ↦ ((bracket z.2 ^ s : ℝ) : ℂ) :=
  (isSymbol_bracket_rpow s).clm_comp Complex.ofRealCLM

/-- `Op(⟨ξ⟩^s)` is the **Bessel potential operator** of order `s`. -/
theorem pseudodiffOpDistrib_bracket_rpow [CompleteSpace F] [FiniteDimensional ℂ F] (s : ℝ) :
    pseudodiffOpDistrib (scalarSymbol F fun z : E × E ↦ ((bracket z.2 ^ s : ℝ) : ℂ))
      = TemperedDistribution.besselPotential E F s := by
  have h : (fun ξ : E ↦ ((bracket ξ ^ s : ℝ) : ℂ))
      = fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by
    ext ξ
    rw [bracket_rpow_eq]
  rw [pseudodiffOpDistrib_scalarSymbol_snd (p := fun ξ ↦ ((bracket ξ ^ s : ℝ) : ℂ))
    (isSymbol_ofReal_bracket_rpow s) (by rw [h]; fun_prop), h]
  rfl

/-! ### Differential operators -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function `(2πi)^k ⟪v₁, ξ⟫ ⋯ ⟪v_k, ξ⟫` has temperate growth. -/
theorem hasTemperateGrowth_prod_inner {k : ℕ} (v : Fin k → E) :
    (fun ξ : E ↦ ∏ i, (2 * π * Complex.I * (⟪v i, ξ⟫ : ℂ))).HasTemperateGrowth := by
  have h (i) : (fun ξ : E ↦ (⟪v i, ξ⟫ : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM ∘L innerSL ℝ (v i)).hasTemperateGrowth
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Fin.prod_univ_succ]
    exact ((Function.HasTemperateGrowth.const _).mul (h 0)).mul (ih (Fin.tail v) fun i ↦ h i.succ)

/-- Derivatives are Fourier multipliers. -/
private theorem lineDerivOp_eq_fourierMultiplierCLM [CompleteSpace F] (v : E) (f : 𝓢(E, F)) :
    ∂_{v} f = (2 * π * Complex.I) • SchwartzMap.fourierMultiplierCLM F
      (fun ξ ↦ (⟪v, ξ⟫ : ℂ)) f := by
  have h : (fun ξ : E ↦ (⟪ξ, v⟫ : ℝ)).HasTemperateGrowth := by fun_prop
  simp only [real_inner_comm _ v]
  rw [SchwartzMap.lineDeriv_eq_fourierMultiplierCLM]
  exact congrArg _ (SchwartzMap.fourierMultiplierCLM_ofReal ℂ h f).symm

/-- Iterated derivatives are Fourier multipliers. -/
theorem iteratedLineDerivOp_eq_fourierMultiplierCLM [CompleteSpace F] {k : ℕ} (v : Fin k → E)
    (f : 𝓢(E, F)) :
    ∂^{v} f = SchwartzMap.fourierMultiplierCLM F
      (fun ξ ↦ ∏ i, (2 * π * Complex.I * (⟪v i, ξ⟫ : ℂ))) f := by
  induction k with
  | zero =>
    simp only [iteratedLineDerivOp_fin_zero, Finset.univ_eq_empty, Finset.prod_empty,
      SchwartzMap.fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply]
  | succ k ih =>
    have h2 : (fun ξ : E ↦ (⟪v 0, ξ⟫ : ℂ)).HasTemperateGrowth :=
      (Complex.ofRealCLM ∘L innerSL ℝ (v 0)).hasTemperateGrowth
    have h3 := hasTemperateGrowth_prod_inner (Fin.tail v)
    rw [iteratedLineDerivOp_succ_left, ih, lineDerivOp_eq_fourierMultiplierCLM,
      SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply h2 h3, ← smul_apply,
      ← SchwartzMap.fourierMultiplierCLM_smul (h2.mul h3)]
    congr 2
    ext ξ
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Fin.prod_univ_succ, Fin.tail]
    ring

/-- The symbol `∑ⱼ (2πi)^{kⱼ} ⟪v_{j,1}, ξ⟫ ⋯ ⟪v_{j,kⱼ}, ξ⟫ cⱼ(x)` of the differential operator
`∑ⱼ cⱼ(x) ∂^{vⱼ}`. -/
def diffOpSymbol (s : Finset κ) {k : κ → ℕ} (v : ∀ j, Fin (k j) → E) (c : κ → E → F →L[ℂ] G)
    (z : E × E) : F →L[ℂ] G :=
  ∑ j ∈ s, (∏ i, (2 * π * Complex.I * (⟪v j i, z.2⟫ : ℂ))) • c j z.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function `(2πi)^k ⟪v₁, ξ⟫ ⋯ ⟪v_k, ξ⟫ c(x)` is a symbol of order `k`, if the derivatives of
`c` are bounded. -/
theorem isSymbol_prod_inner_smul_complex {c : E → F →L[ℂ] G} (hc : ContDiff ℝ ∞ c)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ C) {k : ℕ} (v : Fin k → E) :
    IsSymbol 1 0 k fun z : E × E ↦ (∏ i, (2 * π * Complex.I * (⟪v i, z.2⟫ : ℂ))) • c z.1 := by
  have h := (isSymbol_prod_inner_smul hc hb v).clm_comp
    ((2 * π * Complex.I) ^ k • ContinuousLinearMap.id ℝ (F →L[ℂ] G))
  convert h using 2 with z
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_smul,
    ← Complex.ofReal_prod, Complex.coe_smul]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symbol of a differential operator of order at most `N` whose coefficients have bounded
derivatives is a symbol of order `N`. -/
theorem isSymbol_diffOpSymbol {s : Finset κ} {k : κ → ℕ} (v : ∀ j, Fin (k j) → E)
    {c : κ → E → F →L[ℂ] G} (hc : ∀ j ∈ s, ContDiff ℝ ∞ (c j))
    (hb : ∀ j ∈ s, ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (c j) x‖ ≤ C) {N : ℝ}
    (hN : ∀ j ∈ s, k j ≤ N) : IsSymbol 1 0 N (diffOpSymbol s v c) :=
  IsSymbol.sum fun j hj ↦
    (isSymbol_prod_inner_smul_complex (hc j hj) (hb j hj) (v j)).mono (hN j hj)

/-- **Differential operators** with smooth coefficients whose derivatives are bounded are
pseudodifferential operators: `Op(a) f = ∑ⱼ cⱼ ∂^{vⱼ} f`. -/
theorem pseudodiffOp_diffOpSymbol [CompleteSpace F] [CompleteSpace G] {s : Finset κ} {k : κ → ℕ}
    (v : ∀ j, Fin (k j) → E) {c : κ → E → F →L[ℂ] G} (hc : ∀ j ∈ s, ContDiff ℝ ∞ (c j))
    (hb : ∀ j ∈ s, ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (c j) x‖ ≤ C) (f : 𝓢(E, F))
    (x : E) : pseudodiffOp (diffOpSymbol s v c) f x = ∑ j ∈ s, c j x ((∂^{v j} f : 𝓢(E, F)) x) := by
  have h (j) (hj : j ∈ s) := isSymbol_prod_inner_smul_complex (hc j hj) (hb j hj) (v j)
  let N : ℕ := s.sup k
  have h1 := pseudodiffOp_sum (s := s) (m := (N : ℝ)) (ρ := 1) (δ := 0)
    (a := fun j (z : E × E) ↦ (∏ i, (2 * π * Complex.I * (⟪v j i, z.2⟫ : ℂ))) • c j z.1)
    fun j hj ↦ (h j hj).mono (by exact_mod_cast Finset.le_sup hj)
  have h2 := congrArg (fun T ↦ T f x) h1
  refine h2.trans ?_
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [pseudodiffOp_smul_apply (hasTemperateGrowth_prod_inner (v j)) (h j hj),
    iteratedLineDerivOp_eq_fourierMultiplierCLM]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth function with bounded derivatives has temperate growth. -/
private theorem hasTemperateGrowth_of_bounded {c : E → ℂ} (hc : ContDiff ℝ ∞ c)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ C) : c.HasTemperateGrowth :=
  ⟨hc, fun n ↦ (hb n).elim fun C hC ↦ ⟨0, C, fun x ↦ by simpa using hC x⟩⟩

/-- Multiplication and iterated derivatives of tempered distributions agree with the operations on
Schwartz functions. -/
private theorem smulLeftCLM_iteratedLineDerivOp_coe {c : E → ℂ} (hc : c.HasTemperateGrowth)
    {k : ℕ} (v : Fin k → E) (f : 𝓢(E, F)) :
    TemperedDistribution.smulLeftCLM F c (∂^{v} (f : 𝓢'(E, F)))
      = (SchwartzMap.smulLeftCLM F c (∂^{v} f) : 𝓢'(E, F)) := by
  have h : ∂^{v} (f : 𝓢'(E, F)) = (∂^{v} f : 𝓢(E, F)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ih,
        TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]
  ext φ
  rw [h, TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.coe_apply,
    SchwartzMap.coe_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply hc, smul_eq_mul, smul_smul, mul_comm (c x)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth scalar function times the identity is smooth. -/
theorem contDiff_smul_id {c : E → ℂ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun x ↦ c x • ContinuousLinearMap.id ℂ F :=
  ((ContinuousLinearMap.lsmul ℝ ℂ (E := F →L[ℂ] F)).flip
    (ContinuousLinearMap.id ℂ F)).contDiff.comp hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A scalar function with bounded derivatives times the identity has bounded derivatives. -/
theorem exists_norm_iteratedFDeriv_smul_id_le {c : E → ℂ} (hc : ContDiff ℝ ∞ c)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ C) (n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (fun x ↦ c x • ContinuousLinearMap.id ℂ F) x‖ ≤ C := by
  let L : ℂ →L[ℝ] F →L[ℂ] F :=
    (ContinuousLinearMap.lsmul ℝ ℂ (E := F →L[ℂ] F)).flip (ContinuousLinearMap.id ℂ F)
  obtain ⟨C, hC⟩ := hb n
  refine ⟨‖L‖ * C, fun x ↦ ?_⟩
  have h1 := L.iteratedFDeriv_comp_left hc.contDiffAt (x := x) (i := n) (by exact_mod_cast le_top)
  refine (congrArg norm h1).trans_le ((L.norm_compContinuousMultilinearMap_le _).trans ?_)
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L)

/-- **Differential operators with scalar coefficients on tempered distributions**:
`Op(a) u = ∑ⱼ cⱼ ∂^{vⱼ} u`. -/
theorem pseudodiffOpDistrib_diffOpSymbol [CompleteSpace F] [FiniteDimensional ℂ F]
    {s : Finset κ} {k : κ → ℕ} (v : ∀ j, Fin (k j) → E) {c : κ → E → ℂ}
    (hc : ∀ j ∈ s, ContDiff ℝ ∞ (c j))
    (hb : ∀ j ∈ s, ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (c j) x‖ ≤ C) (u : 𝓢'(E, F)) :
    pseudodiffOpDistrib (diffOpSymbol s v fun j x ↦ c j x • ContinuousLinearMap.id ℂ F) u
      = ∑ j ∈ s, TemperedDistribution.smulLeftCLM F (c j) (∂^{v j} u) := by
  have hc' (j) (hj : j ∈ s) := contDiff_smul_id (F := F) (hc j hj)
  have hb' (j) (hj : j ∈ s) := exists_norm_iteratedFDeriv_smul_id_le (F := F) (hc j hj) (hb j hj)
  let N : ℕ := s.sup k
  have ha : IsSymbol 1 0 N (diffOpSymbol s v fun j x ↦ c j x • ContinuousLinearMap.id ℂ F) :=
    isSymbol_diffOpSymbol v hc' hb' fun j hj ↦ by exact_mod_cast Finset.le_sup hj
  let T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) := ∑ j ∈ s, TemperedDistribution.smulLeftCLM F (c j) ∘L
    iteratedLineDerivOpCLM ℂ 𝓢'(E, F) (v j)
  have hT (u : 𝓢'(E, F)) : T u = ∑ j ∈ s, TemperedDistribution.smulLeftCLM F (c j) (∂^{v j} u) := by
    simp only [T, sum_apply]
    rfl
  suffices h : pseudodiffOpDistrib (diffOpSymbol s v fun j x ↦ c j x • ContinuousLinearMap.id ℂ F)
      = T by rw [h, hT]
  refine temperedDistribution_clm_ext fun f ↦ ?_
  rw [hT, pseudodiffOpDistrib_coe ha, Finset.sum_congr rfl fun j hj ↦
    smulLeftCLM_iteratedLineDerivOp_coe (hasTemperateGrowth_of_bounded (hc j hj) (hb j hj)) (v j) f,
    ← map_sum]
  congr 1
  ext x
  rw [pseudodiffOp_diffOpSymbol v hc' hb', sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_of_bounded (hc j hj) (hb j hj))]
  rfl

end PDEResLib

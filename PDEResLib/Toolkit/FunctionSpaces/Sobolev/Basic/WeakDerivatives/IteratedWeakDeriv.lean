import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Euclidean.Distributional

/-!
# Iterated weak directional derivatives

Let `E` be a finite-dimensional real normed space, `μ` a measure on `E`, `Ω : Opens E` and `F` a
real Banach space. For directions `s : Fin n → E`, a locally integrable `g` is the **iterated weak
derivative** `∂_{s 0} ⋯ ∂_{s (n-1)} f` of a locally integrable `f` on `Ω` (Evans' weak
`α`-derivative, without assuming that the lower-order derivatives exist) if

  `∫_Ω D^n φ x s • f x ∂μ = (-1)ⁿ ∫_Ω φ x • g x ∂μ`  for every test function `φ ∈ 𝓓(Ω, ℝ)`.

No new definition is made: this is the statement `∂^{s} T_f = T_g` about Mathlib's iterated line
derivative `LineDeriv.iteratedLineDerivOp` of the distribution `T_f = toDistribution μ Ω f`
(`Sobolev/Basic/Distribution/Basic.lean`). Uniqueness of `g` is the injectivity of `toDistribution`
(`PDEResLib.toDistribution_inj`), and linearity is the linearity of `∂^{s}`
(`LineDeriv.iteratedLineDerivOp_add`, `LineDeriv.iteratedLineDerivOp_smul`) and of
`toDistribution` (`PDEResLib.toDistribution_add`, `PDEResLib.toDistribution_smul`).

## Main results

* `PDEResLib.testFunction_iteratedLineDerivOp_apply`: `(∂^{s} φ) x = D^n φ x s` for a test
  function `φ`.
* `PDEResLib.iteratedLineDerivOp_apply_testFunction`: `(∂^{s} T) φ = (-1)ⁿ T (∂^{s} φ)` for a
  distribution `T`.
* `PDEResLib.iteratedLineDerivOp_toDistribution_eq_iff`: **the integration-by-parts form**:
  `∂^{s} T_f = T_g` if and only if `∫_Ω D^n φ (s) • f = (-1)ⁿ ∫_Ω φ • g` for all test functions.
* `PDEResLib.ae_eq_of_forall_setIntegral_iteratedFDeriv_smul_eq`: uniqueness of iterated weak
  derivatives, up to `μ`-a.e. equality on `Ω`.
* `PDEResLib.MemWkp.iteratedLineDerivOp_toDistribution`: for `f ∈ W^{k,p}(Ω; F)`, `1 ≤ p`, and
  `n ≤ k`, the iterated weak derivative along `s` is `x ↦ D^n f x s`.
* `PDEResLib.locallyIntegrableOn_of_forall_memLp_restrict`: a function in `Lᵖ(K)` for every
  compact `K ⊆ U` (`1 ≤ p`) is locally integrable on the open set `U`.
-/

open MeasureTheory TopologicalSpace Filter Distributions LineDeriv
open scoped ENNReal

noncomputable section

namespace PDEResLib

/-! ### Iterated line derivatives of test functions and distributions -/

section Iterated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- The iterated line derivative of a test function is its iterated differential:
`(∂^{s} φ) x = D^n φ x s`. -/
theorem testFunction_iteratedLineDerivOp_apply {n : ℕ} (s : Fin n → E) (φ : 𝓓(Ω, ℝ)) (x : E) :
    (∂^{s} φ : 𝓓(Ω, ℝ)) x = iteratedFDeriv ℝ n φ x s := by
  induction n generalizing x with
  | zero => simp [iteratedLineDerivOp_fin_zero]
  | succ n ih =>
    have e : ((∂^{Fin.tail s} φ : 𝓓(Ω, ℝ)) : E → ℝ) =
        fun y => iteratedFDeriv ℝ n φ y (Fin.tail s) :=
      funext fun y => ih (Fin.tail s) y
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (φ : E → ℝ)) x :=
      (φ.contDiff.differentiable_iteratedFDeriv
        (by exact_mod_cast ENat.coe_lt_top n)) x
    rw [iteratedLineDerivOp_succ_left, testFunction_lineDerivOp_apply, e,
      fderiv_continuousMultilinear_apply_const_apply hd, iteratedFDeriv_succ_apply_left]

/-- `∂^{tail s} (∂_{s 0} φ) = ∂^{s} φ` for a test function `φ` (the line derivatives of a smooth
function commute). -/
theorem testFunction_iteratedLineDerivOp_tail_lineDerivOp {n : ℕ} (s : Fin (n + 1) → E)
    (φ : 𝓓(Ω, ℝ)) :
    (∂^{Fin.tail s} (∂_{s 0} φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) = ∂^{s} φ := by
  refine TestFunction.ext fun x => ?_
  rw [testFunction_iteratedLineDerivOp_apply, testFunction_iteratedLineDerivOp_apply,
    iteratedFDeriv_testFunction_lineDerivOp_apply]
  have e : (Fin.snoc (Fin.tail s) (s 0) : Fin (n + 1) → E) = s ∘ finRotate (n + 1) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.tail]
      rw [finRotate_apply, Fin.coeSucc_eq_succ]
  rw [e, iteratedFDeriv_comp_perm_of_contDiff (φ.contDiff.contDiffAt.of_le (mod_cast le_top))]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated distributional derivative on a test function:
`(∂^{s} T) φ = (-1)ⁿ T (∂^{s} φ)`. -/
theorem iteratedLineDerivOp_apply_testFunction {n : ℕ} (s : Fin n → E) (T : 𝓓'(Ω, F))
    (φ : 𝓓(Ω, ℝ)) : (∂^{s} T : 𝓓'(Ω, F)) φ = (-1 : ℝ) ^ n • T (∂^{s} φ) := by
  induction n generalizing T φ with
  | zero => simp [iteratedLineDerivOp_fin_zero]
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, Distribution.lineDerivOp_apply_apply, map_neg, ih,
      testFunction_iteratedLineDerivOp_tail_lineDerivOp, pow_succ, mul_neg_one, neg_smul]

end Iterated

/-! ### The integration-by-parts form -/

section Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f g g₁ g₂ : E → F}

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- **Iterated weak derivatives as distributional derivatives**: for `f`, `g` locally integrable
on `Ω`, `∂^{s} T_f = T_g` in `𝓓'(Ω, F)` if and only if
`∫_Ω D^n φ x s • f x ∂μ = (-1)ⁿ ∫_Ω φ x • g x ∂μ` for every test function `φ`. -/
theorem iteratedLineDerivOp_toDistribution_eq_iff (hf : LocallyIntegrableOn f Ω μ)
    (hg : LocallyIntegrableOn g Ω μ) {n : ℕ} (s : Fin n → E) :
    ∂^{s} (toDistribution μ Ω f : 𝓓'(Ω, F)) = toDistribution μ Ω g ↔
      ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, iteratedFDeriv ℝ n φ x s • f x ∂μ =
        (-1 : ℝ) ^ n • ∫ x in Ω, φ x • g x ∂μ := by
  have key : ∀ φ : 𝓓(Ω, ℝ), (∂^{s} (toDistribution μ Ω f : 𝓓'(Ω, F)) : 𝓓'(Ω, F)) φ =
      (-1 : ℝ) ^ n • ∫ x in Ω, iteratedFDeriv ℝ n φ x s • f x ∂μ := fun φ => by
    rw [iteratedLineDerivOp_apply_testFunction, toDistribution_apply hf]
    simp only [testFunction_iteratedLineDerivOp_apply]
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  constructor
  · intro h φ
    have := DFunLike.congr_fun h φ
    rw [key, toDistribution_apply hg] at this
    rw [← this, smul_smul, hsq, one_smul]
  · intro h
    ext φ
    rw [key, toDistribution_apply hg, h, smul_smul, hsq, one_smul]

/-- **Uniqueness of iterated weak derivatives**: if `g₁` and `g₂` are locally integrable on `Ω`
and both satisfy `∫_Ω D^n φ (s) • f = (-1)ⁿ ∫_Ω φ • gᵢ` for every test function `φ`, then
`g₁ = g₂` `μ`-a.e. on `Ω`. -/
theorem ae_eq_of_forall_setIntegral_iteratedFDeriv_smul_eq (hg₁ : LocallyIntegrableOn g₁ Ω μ)
    (hg₂ : LocallyIntegrableOn g₂ Ω μ) {n : ℕ} (s : Fin n → E)
    (h₁ : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, iteratedFDeriv ℝ n φ x s • f x ∂μ =
      (-1 : ℝ) ^ n • ∫ x in Ω, φ x • g₁ x ∂μ)
    (h₂ : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, iteratedFDeriv ℝ n φ x s • f x ∂μ =
      (-1 : ℝ) ^ n • ∫ x in Ω, φ x • g₂ x ∂μ) :
    g₁ =ᵐ[μ.restrict Ω] g₂ := by
  refine ae_eq_of_integral_testFunction_smul_eq hg₁ hg₂ fun φ => ?_
  have h := (h₁ φ).symm.trans (h₂ φ)
  have hne : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact smul_right_injective F hne h

/-- **Iterated weak derivatives of Sobolev functions**: for `f ∈ W^{k,p}(Ω; F)` with `1 ≤ p` and
`n ≤ k`, the iterated weak derivative of `f` along `s : Fin n → E` is `x ↦ D^n f x s`:
`∂^{s} T_f = T_{D^n f (s)}`. -/
theorem MemWkp.iteratedLineDerivOp_toDistribution [IsLocallyFiniteMeasure μ] {p : ℝ≥0∞}
    {k : ℕ} (h : MemWkp μ Ω p k f) (hp : 1 ≤ p) {n : ℕ} (hn : n ≤ k) (s : Fin n → E) :
    ∂^{s} (toDistribution μ Ω f : 𝓓'(Ω, F)) =
      toDistribution μ Ω (fun x => weakIteratedFDeriv μ Ω n f x s) := by
  have hf : LocallyIntegrableOn f Ω μ := locallyIntegrableOn_of_memLp_restrict h.memLp hp
  have hD : LocallyIntegrableOn (fun x => weakIteratedFDeriv μ Ω n f x s) Ω μ :=
    locallyIntegrableOn_of_memLp_restrict
      (memLp_apply_const (h.memLp_weakIteratedFDeriv hn) s) hp
  exact (iteratedLineDerivOp_toDistribution_eq_iff hf hD s).2 fun φ =>
    h.setIntegral_iteratedFDeriv_smul_eq hn φ s

end Weak

/-! ### Locally `Lᵖ` functions -/

/-- A function lying in `Lᵖ(K)` for every compact `K ⊆ U` (`1 ≤ p`) is locally integrable on the
open set `U`, for a measure finite on compact sets. -/
theorem locallyIntegrableOn_of_forall_memLp_restrict {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ]
    {G : Type*} [NormedAddCommGroup G] {f : X → G} {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Set X}
    (hU : IsOpen U) (hf : ∀ K, IsCompact K → K ⊆ U → MemLp f p (μ.restrict K)) :
    LocallyIntegrableOn f U μ := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (hf K hK hKU).integrable hp

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Real
import PDEResLib.HyperbolicEquations.SymmetricSystems.Linear.Basic

/-!
# Quasilinear symmetric hyperbolic systems with affine coefficients: the operator

The system is

  `∂ₜU + Σₖ Aₖ(U) ∂ₖU = 0`,   `Aₖ(U) = A⁰ₖ + Σⱼ Uⱼ Aʲₖ`,

for `U : ℝⁿ → ℝᵐ`, with real symmetric matrices `A⁰ₖ`, `Aʲₖ` (`AffineCoeff`). Isentropic
compressible Euler in sound-speed variables, linearized about nothing (`U = Ū + u` with a constant
state `Ū` is absorbed into `A⁰`), has this form. Fields are elements of the Bessel potential space
`𝐇[n, m] s = Hˢ(ℝⁿ; ℂᵐ)` (`PDEResLib.BesselPotentialSpace (Sp n) (EuclideanSpace ℂ (Fin m)) s 2`,
built on Mathlib's `MemSobolev`), and real fields those of `𝐇ᵣ[n, m] s`
(`BesselPotentialSpace.realSubmodule`); both notations are scoped in
`HyperbolicEquations.Quasilinear`.

## Main definitions

* `AffineCoeff n m`; `matMap A` (a real matrix acting on fields);
* `opConst a r = Σₖ A⁰ₖ ∂ₖ : H^{r+1} → Hʳ`;
* `opVar a hr hrs : Hˢ × H^{r+1} → Hʳ`, `(v, u) ↦ Σₖⱼ Aʲₖ (vⱼ ∂ₖu)` (`n/2 < r ≤ s`);
* `quasiOp a hr hrs v = opConst a r + opVar a hr hrs v`, i.e. `u ↦ Σₖ Aₖ(v) ∂ₖu`;
* `opVarL2 a hs : L² × Hˢ → L²` (`s > n/2 + 1`), the variable part with a rough first argument.

## Main statements

* `exists_norm_opConst_le`, `exists_norm_opVar_le`, `exists_norm_opVarL2_le` — bounds;
* `incl_quasiOp` — compatibility between levels; `incl_opVar_eq_opVarL2`;
* `IsRealVector.quasiOp` — real fields go to real fields.
-/

open PDEResLib PDEResLib.BesselPotentialSpace

noncomputable section

namespace HyperbolicEquations.Quasilinear

/-- `𝐇[n, m] s = Hˢ(ℝⁿ; ℂᵐ)`: `m`-component fields on `ℝⁿ` in the Bessel potential space. -/
scoped notation "𝐇[" n ", " m "] " s:max =>
  PDEResLib.BesselPotentialSpace (Sp n) (EuclideanSpace ℂ (Fin m)) s 2

/-- `𝐇ᵣ[n, m] s`: the real fields in `Hˢ(ℝⁿ; ℂᵐ)`, a real Hilbert space. -/
scoped notation "𝐇ᵣ[" n ", " m "] " s:max =>
  {x // x ∈ PDEResLib.BesselPotentialSpace.realSubmodule (Sp n) s (Fin m)}

/-- Affine coefficients `Aₖ(U) = A⁰ₖ + Σⱼ Uⱼ Aʲₖ` with real symmetric matrices. -/
structure AffineCoeff (n m : ℕ) where
  /-- The constant part `A⁰ₖ`. -/
  A0 : Fin n → Matrix (Fin m) (Fin m) ℝ
  /-- The linear part `Aʲₖ` (index order `k`, then `j`). -/
  A1 : Fin n → Fin m → Matrix (Fin m) (Fin m) ℝ
  /-- For every `k`, `(A0 k).IsSymm`. -/
  symm0 : ∀ k, (A0 k).IsSymm
  /-- For every `k j`, `(A1 k j).IsSymm`. -/
  symm1 : ∀ k j, (A1 k j).IsSymm

variable {n m : ℕ} (a : AffineCoeff n m) {s r : ℝ}

/-- The coordinate vector `eₖ ∈ ℝⁿ`. -/
abbrev ek (k : Fin n) : Sp n := EuclideanSpace.single k 1

/-- If `(n : ℝ) / 2 < r`, then `(Module.finrank ℝ (Sp n) : ℝ)` is strictly less than `2 * r`. -/
theorem finrank_lt {r : ℝ} (hr : (n : ℝ) / 2 < r) : (Module.finrank ℝ (Sp n) : ℝ) < 2 * r := by
  rw [finrank_euclideanSpace, Fintype.card_fin]; linarith

/-- If `(n : ℝ) / 2 + 1 < s`, then `1` is strictly less than `s`. -/
theorem one_lt_of_half_add_one_lt (hs : (n : ℝ) / 2 + 1 < s) : 1 < s := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The scalar product `ℂ × ℂ → ℂ` is real: `conj a * conj b = conj (a b)`. -/
theorem mul_conj_conj (x y : ℂ) :
    ContinuousLinearMap.mul ℂ ℂ ((starRingEnd ℂ) x) ((starRingEnd ℂ) y) =
      (starRingEnd ℂ) (ContinuousLinearMap.mul ℂ ℂ x y) := by
  simp

/-! ### Auxiliary constructions -/

section Aux

open MeasureTheory Filter

/-- A field assembled from component maps. -/
private def ofComps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : ℝ}
    (f : Fin m → E →L[ℂ] PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2) : E →L[ℂ] 𝐇[n, m] t :=
  (componentsₗᵢ (Sp n) t (Fin m)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin m ↦ PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi f))

/-- `component i (ofComps f x)` equals `f i x`. -/
private theorem comp_ofComps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : ℝ}
    (f : Fin m → E →L[ℂ] PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2) (x : E) (i : Fin m) :
    component i (ofComps f x) = f i x := by
  simp [ofComps]

/-- The field with `i`-th component `F` and all others zero. -/
private def single {t : ℝ} (i : Fin m) :
    PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2 →L[ℂ] 𝐇[n, m] t :=
  ofComps fun i' ↦ if i' = i then ContinuousLinearMap.id ℂ _ else 0

/-- `component i' (single i F)` equals `if i' = i then F else 0`. -/
private theorem comp_single {t : ℝ} (i i' : Fin m)
    (F : PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2) :
    component i' (single i F) = if i' = i then F else 0 := by
  rw [single, comp_ofComps]; split_ifs <;> rfl

/-- A bilinear field assembled from bilinear component maps. -/
private def ofComps₂ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {t : ℝ}
    (Φ : Fin m → E →L[ℂ] F →L[ℂ] PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2) :
    E →L[ℂ] F →L[ℂ] 𝐇[n, m] t :=
  ∑ i, (ContinuousLinearMap.compL ℂ F _ _ (single i)).comp (Φ i)

/-- `component i (ofComps₂ Φ x y)` equals `Φ i x y`. -/
private theorem comp_ofComps₂ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {t : ℝ}
    (Φ : Fin m → E →L[ℂ] F →L[ℂ] PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2) (x : E) (y : F)
    (i : Fin m) : component i (ofComps₂ Φ x y) = Φ i x y := by
  simp only [ofComps₂, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, map_sum, comp_single, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- The norm of `u` is bounded above by `∑ i, ‖component i u‖`. -/
private theorem norm_le_sum_comp {t : ℝ} (u : 𝐇[n, m] t) : ‖u‖ ≤ ∑ i, ‖component i u‖ := by
  have h2 : ∑ i, ‖component i u‖ ^ 2 ≤ (∑ i, ‖component i u‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  rw [← norm_sq_eq_sum] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    two_ne_zero).1 h2

/-- The product `(F, G) ↦ F G`, `Hᵗ × H⁰ → H⁰`, `t > n/2` (the Fourier transform of `F` is
integrable). -/
private def mulL2CLM {t : ℝ} (ht : (Module.finrank ℝ (Sp n) : ℝ) < 2 * t) :
    PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2 →L[ℂ] PDEResLib.BesselPotentialSpace
    (Sp n) ℂ 0 2 →L[ℂ]
      PDEResLib.BesselPotentialSpace (Sp n) ℂ 0 2 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun F G ↦ bilinMulL2 (E := Sp n) (ContinuousLinearMap.mul ℂ ℂ)
      (integrable_fourierRep ht F) G)
      (fun F F' G ↦ bilinMulL2_add_left _ (integrable_fourierRep ht F) G
        (integrable_fourierRep ht F') (integrable_fourierRep ht (F + F')))
      (fun c F G ↦ bilinMulL2_smul_left _ (integrable_fourierRep ht F) G c
        (integrable_fourierRep ht (c • F)))
      (fun F G G' ↦ map_add _ G G')
      (fun c F G ↦ map_smul _ c G))
    (‖ContinuousLinearMap.mul ℂ ℂ‖ * (sobolevEmbeddingConst (Sp n) t).toReal) fun F G ↦ by
      refine (norm_bilinMulL2_apply_le _ (integrable_fourierRep ht F) G).trans ?_
      calc _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ *
            ((sobolevEmbeddingConst (Sp n) t).toReal * ‖F‖) * ‖G‖ := by
            gcongr
            exact integral_norm_fourierRep_le ht F
        _ = _ := by ring

/-- If `(Module.finrank ℝ (Sp n) : ℝ) < 2 * t`, then `mulL2CLM ht F G` equals `bilinMulL2 (E := Sp
n) (ContinuousLinearMap.mul ℂ ℂ) (integrable_fourierRep ht F) G`. -/
private theorem mulL2CLM_apply {t : ℝ} (ht : (Module.finrank ℝ (Sp n) : ℝ) < 2 * t)
    (F : PDEResLib.BesselPotentialSpace (Sp n) ℂ t 2)
    (G : PDEResLib.BesselPotentialSpace (Sp n) ℂ 0 2) :
    mulL2CLM ht F G =
      bilinMulL2 (E := Sp n) (ContinuousLinearMap.mul ℂ ℂ) (integrable_fourierRep ht F) G :=
  rfl

end Aux

/-- A real `m × m` matrix acting on `ℂᵐ`-valued fields. -/
def matMap (A : Matrix (Fin m) (Fin m) ℝ) : 𝐇[n, m] s →L[ℂ] 𝐇[n, m] s :=
  ofComps fun i ↦ ∑ l, ((A i l : ℝ) : ℂ) • component l

/-- `component i (matMap A u)` expands as the sum `∑ l, ((A i l : ℝ) : ℂ) • component l u`. -/
theorem comp_matMap (A : Matrix (Fin m) (Fin m) ℝ) (u : 𝐇[n, m] s) (i : Fin m) :
    component i (matMap A u) = ∑ l, ((A i l : ℝ) : ℂ) • component l u := by
  rw [matMap, comp_ofComps, _root_.sum_apply]
  rfl

/-- The norm of `(matMap A u : 𝐇[n, m] s)` is bounded above by `(∑ i, ∑ l, ‖A i l‖) * ‖u‖`. -/
private theorem norm_matMap_le (A : Matrix (Fin m) (Fin m) ℝ) (u : 𝐇[n, m] s) :
    ‖(matMap A u : 𝐇[n, m] s)‖ ≤ (∑ i, ∑ l, ‖A i l‖) * ‖u‖ := by
  refine (norm_le_sum_comp _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [comp_matMap, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_smul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (norm_component_le u l) (norm_nonneg _)

/-- The constant-coefficient part `Σₖ A⁰ₖ ∂ₖ : H^{r+1} → Hʳ`. -/
def opConst (a : AffineCoeff n m) (r : ℝ) : 𝐇[n, m] (r + 1) →L[ℂ] 𝐇[n, m] r :=
  ∑ k, (matMap (a.A0 k)).comp
    ((inclusion _ (s' := r) (s := r + 1 - 1) (by linarith)).comp (lineDerivCLM _ (ek k)))

/-- Each component of the constant-coefficient operator is a sum of coordinate derivatives
weighted by the entries of the coefficient matrices. -/
theorem comp_opConst (r : ℝ) (u : 𝐇[n, m] (r + 1)) (i : Fin m) :
    component i (opConst a r u) = ∑ k, ∑ l, ((a.A0 k i l : ℝ) : ℂ) •
      inclusion ℂ (s' := r) (s := r + 1 - 1) (by linarith)
        (lineDerivCLM ℂ (ek k) (component l u)) := by
  simp only [opConst, _root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum, comp_matMap,
    component_inclusion, component_lineDerivCLM]

/-- The variable part `(v, u) ↦ Σₖⱼ Aʲₖ (vⱼ ∂ₖu) : Hˢ × H^{r+1} → Hʳ`, `n/2 < r ≤ s`. -/
def opVar (a : AffineCoeff n m) (hr : (n : ℝ) / 2 < r) (hrs : r ≤ s) :
    𝐇[n, m] s →L[ℂ] 𝐇[n, m] (r + 1) →L[ℂ] 𝐇[n, m] r :=
  ofComps₂ fun i ↦ ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m, ((a.A1 k j i l : ℝ) : ℂ) •
    (bilinMulCLM (E := Sp n) (s := r) (ContinuousLinearMap.mul ℂ ℂ)
    (finrank_lt (n := n) hr)).bilinearComp
      ((inclusion ℂ hrs).comp (component j))
      ((inclusion ℂ (s' := r) (s := r + 1 - 1) (by linarith)).comp
        ((lineDerivCLM ℂ (ek k)).comp (component l)))

/-- Each component of the variable-coefficient operator expands as a sum of products of the
background components and the directional derivatives of the input. -/
theorem comp_opVar (hr : (n : ℝ) / 2 < r) (hrs : r ≤ s) (v : 𝐇[n, m] s)
    (u : 𝐇[n, m] (r + 1)) (i : Fin m) :
    component i (opVar a hr hrs v u) = ∑ k : Fin n, ∑ j : Fin m, ∑ l :
      Fin m, ((a.A1 k j i l : ℝ) : ℂ) •
      bilinMulCLM (E := Sp n) (s := r) (ContinuousLinearMap.mul ℂ ℂ) (finrank_lt (n := n) hr)
      (inclusion ℂ hrs (component j v))
        (inclusion ℂ (s' := r) (s := r + 1 - 1) (by linarith)
          (lineDerivCLM ℂ (ek k) (component l u))) := by
  simp only [opVar, comp_ofComps₂, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]

/-- The quasilinear operator `u ↦ Σₖ Aₖ(v) ∂ₖu : H^{r+1} → Hʳ`, for `v ∈ Hˢ`. -/
def quasiOp (a : AffineCoeff n m) (hr : (n : ℝ) / 2 < r) (hrs : r ≤ s) (v : 𝐇[n, m] s) :
    𝐇[n, m] (r + 1) →L[ℂ] 𝐇[n, m] r :=
  opConst a r + opVar a hr hrs v

/-- If `(n : ℝ) / 2 < r` and `r ≤ s`, then `quasiOp a hr hrs v u` equals `opConst a r u + opVar a
hr hrs v u`. -/
theorem quasiOp_apply (hr : (n : ℝ) / 2 < r) (hrs : r ≤ s) (v : 𝐇[n, m] s)
    (u : 𝐇[n, m] (r + 1)) :
    quasiOp a hr hrs v u = opConst a r u + opVar a hr hrs v u := rfl

/-- There exists `C : ℝ` such that `C` is nonnegative and for every `(r : ℝ) (u : 𝐇[n, m] (r +
1))`, the norm of `opConst a r u` is bounded above by `C * ‖u‖`. -/
theorem exists_norm_opConst_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (u : 𝐇[n, m] (r + 1)), ‖opConst a r u‖ ≤ C * ‖u‖ := by
  refine ⟨∑ k, (∑ i, ∑ l, ‖a.A0 k i l‖) * (2 * Real.pi * ‖ek k‖), by positivity,
    fun r u ↦ ?_⟩
  simp only [opConst, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ (norm_matMap_le _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_inclusion_apply_le _ _).trans (norm_lineDerivCLM_le _ _)

/-- If `(n : ℝ) / 2 < r` and `r ≤ s`, then there exists `C : ℝ` such that `C` is nonnegative and
for every `(v : 𝐇[n, m] s) (u : 𝐇[n, m] (r + 1))`, the norm of `opVar a hr hrs v u` is bounded
above by `C * ‖v‖ * ‖u‖`. -/
theorem exists_norm_opVar_le (hr : (n : ℝ) / 2 < r) (hrs : r ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : 𝐇[n, m] s) (u : 𝐇[n, m] (r + 1)),
      ‖opVar a hr hrs v u‖ ≤ C * ‖v‖ * ‖u‖ :=
  ⟨‖opVar a hr hrs‖, ContinuousLinearMap.opNorm_nonneg _, fun v u ↦
    (opVar a hr hrs).le_opNorm₂ v u⟩

/-- Compatibility between levels: for `n/2 < r' ≤ r`, including the `Hʳ` result into `H^{r'}`
equals applying the operator at level `r'` to the included argument. -/
theorem incl_quasiOp {r' : ℝ} (hr : (n : ℝ) / 2 < r) (hrs : r ≤ s) (hr' : (n : ℝ) / 2 < r')
    (h : r' ≤ r) (v : 𝐇[n, m] s) (u : 𝐇[n, m] (r + 1)) :
    inclusion _ h (quasiOp a hr hrs v u)
      = quasiOp a hr' (h.trans hrs) v (inclusion _ (by linarith) u) := by
  refine ext_component fun i ↦ ?_
  rw [component_inclusion, quasiOp_apply, quasiOp_apply]
  rw [map_add, map_add, map_add]
  rw [comp_opConst, comp_opConst, comp_opVar, comp_opVar]
  simp only [map_sum, map_smul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    refine congrArg (((a.A0 k i l : ℝ) : ℂ) • ·) (ext ?_)
    simp only [toDistribution_inclusion, toDistribution_lineDerivCLM, component_inclusion]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    refine congrArg (((a.A1 k j i l : ℝ) : ℂ) • ·) ?_
    refine eq_of_fourierRep_ae_eq ?_
    refine (fourierRep_inclusion _ _).trans ((fourierRep_bilinMulCLM _ _ _ _).trans ?_)
    refine Filter.EventuallyEq.trans ?_ (fourierRep_bilinMulCLM _ _ _ _).symm
    refine Filter.EventuallyEq.of_eq (MeasureTheory.convolution_congr _ ?_ ?_)
    · exact fourierRep_ae_eq _ _ (by simp only [toDistribution_inclusion])
    · exact fourierRep_ae_eq _ _ (by
        simp only [toDistribution_inclusion, toDistribution_lineDerivCLM, component_inclusion])

/-- Assume `(n : ℝ) / 2 < r`, `r ≤ s`, `v` is real, and `u` is real. Then `quasiOp a hr hrs v u`
is real. -/
theorem IsRealVector.quasiOp (hr : (n : ℝ) / 2 < r) (hrs : r ≤ s) {v : 𝐇[n, m] s}
    (hv : IsRealVector v) {u : 𝐇[n, m] (r + 1)} (hu : IsRealVector u) :
    IsRealVector (quasiOp a hr hrs v u) := by
  intro i
  rw [quasiOp_apply, map_add, comp_opConst, comp_opVar]
  refine (isReal_sum _ fun k _ ↦ isReal_sum _ fun l _ ↦ ?_).add
    (isReal_sum _ fun k _ ↦ isReal_sum _ fun j _ ↦ isReal_sum _ fun l _ ↦ ?_)
  · exact (((hu l).lineDerivCLM _).inclusion _).real_smul _
  · exact (IsReal.bilinMulCLM mul_conj_conj _ ((hv j).inclusion _)
      (((hu l).lineDerivCLM _).inclusion _)).real_smul _

/-- The variable part with a rough first argument: `L² × Hˢ → L²`, `s > n/2 + 1` (multiplication
by `∂ₖuₗ`, whose Fourier transform is integrable). -/
def opVarL2 (a : AffineCoeff n m) (hs : (n : ℝ) / 2 + 1 < s) :
    𝐇[n, m] 0 →L[ℂ] 𝐇[n, m] s →L[ℂ] 𝐇[n, m] 0 :=
  ofComps₂ fun i ↦ ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin m, ((a.A1 k j i l : ℝ) : ℂ) •
    (mulL2CLM (finrank_lt (r := s - 1) (by linarith))).flip.bilinearComp (component j)
      ((lineDerivCLM ℂ (ek k)).comp (component l))

/-- The $L^2$ realization of the variable-coefficient operator has the same componentwise product
formula. -/
private theorem comp_opVarL2 (hs : (n : ℝ) / 2 + 1 < s) (v : 𝐇[n, m] 0)
    (u : 𝐇[n, m] s) (i : Fin m) :
    component i (opVarL2 a hs v u) = ∑ k : Fin n, ∑ j : Fin m, ∑ l :
      Fin m, ((a.A1 k j i l : ℝ) : ℂ) •
      bilinMulL2 (E := Sp n) (ContinuousLinearMap.mul ℂ ℂ)
        (integrable_fourierRep (E := Sp n) (F := ℂ) (s := s - 1)
        (finrank_lt (n := n) (r := s - 1) (by linarith))
          (lineDerivCLM ℂ (ek k) (component l u))) (component j v) := by
  simp only [opVarL2, comp_ofComps₂, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, mulL2CLM_apply]

/-- The variable-coefficient operator agrees with its $L^2$ realization under the Sobolev
inclusions. -/
theorem incl_opVar_eq_opVarL2 (hs : (n : ℝ) / 2 + 1 < s) (v u : 𝐇[n, m] s) :
    inclusion _ (s' := 0) (by linarith [one_lt_of_half_add_one_lt hs])
        (opVar a (r := s - 1) (by linarith) (by linarith) v (inclusion _ (by linarith) u))
      = opVarL2 a hs (inclusion _ (by linarith [one_lt_of_half_add_one_lt hs]) v) u := by
  refine ext_component fun i ↦ ?_
  rw [component_inclusion, comp_opVar, comp_opVarL2]
  simp only [map_sum, map_smul, component_inclusion]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  refine congrArg (((a.A1 k j i l : ℝ) : ℂ) • ·) ?_
  have hflip : (ContinuousLinearMap.mul ℂ ℂ).flip = ContinuousLinearMap.mul ℂ ℂ := by
    ext; simp
  refine eq_of_fourierRep_ae_eq ?_
  refine (fourierRep_inclusion _ _).trans ((fourierRep_bilinMulCLM _ _ _ _).trans ?_)
  refine Filter.EventuallyEq.trans ?_ (fourierRep_bilinMulL2 _ _ _).symm
  rw [← MeasureTheory.convolution_flip, hflip]
  refine Filter.EventuallyEq.of_eq (MeasureTheory.convolution_congr _ ?_ ?_)
  · exact fourierRep_ae_eq _ _ (by
      simp only [toDistribution_inclusion, toDistribution_lineDerivCLM])
  · exact fourierRep_ae_eq _ _ (by simp only [toDistribution_inclusion])

/-- If `(n : ℝ) / 2 + 1 < s`, then there exists `C : ℝ` such that `C` is nonnegative and for every
`(v : 𝐇[n, m] 0) (u : 𝐇[n, m] s)`, the norm of `opVarL2 a hs v u` is bounded above by `C * ‖v‖ *
‖u‖`. -/
theorem exists_norm_opVarL2_le (hs : (n : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : 𝐇[n, m] 0) (u : 𝐇[n, m] s),
      ‖opVarL2 a hs v u‖ ≤ C * ‖v‖ * ‖u‖ :=
  ⟨‖opVarL2 a hs‖, ContinuousLinearMap.opNorm_nonneg _, fun v u ↦
    (opVarL2 a hs).le_opNorm₂ v u⟩

end HyperbolicEquations.Quasilinear

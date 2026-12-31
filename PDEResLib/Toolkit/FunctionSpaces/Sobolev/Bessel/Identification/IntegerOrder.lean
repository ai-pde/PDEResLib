import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Identification.WeakDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Inclusion
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Space

/-!
# `W^{k,2}(E) = H^k(E)`

For a finite-dimensional real inner-product space `E` with Lebesgue measure and a complex Hilbert
space `F`, the weak-derivative Sobolev space `W^{k,2}(E; F)` (`PDEResLib.MemWkp volume ⊤ 2 k`,
bundled as `PDEResLib.WkpSpace`) and the Bessel potential space `H^k(E; F)` (Mathlib's
`TemperedDistribution.MemSobolev k 2`, bundled as `PDEResLib.BesselPotentialSpace`) coincide, with
equivalent norms. The proof is on the Fourier side (Mathlib's convention
`𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`): the weak differentials `D^j f` satisfy
`𝓕(D^j f (m₁, …, m_j)) = ∏ᵢ 2πi⟪ξ, mᵢ⟫ 𝓕f`, hence, measuring `D^j f` pointwise in the Frobenius
norm, `‖D^j f‖²_{L²} = ∫ (2π‖ξ‖)^{2j} ‖𝓕f(ξ)‖² dξ`.

## Main results

* `HasWeakFTaylorSeriesUpTo.iteratedLineDerivOp_toTemperedDistribution`,
  `MemWkp.iteratedLineDerivOp_toTemperedDistribution`: weak differentials in `Lᵖ` are the iterated
  distributional derivatives, `∂^{m} f = D^j f (m)` in `𝓢'(E, F)`;
  `MemWkp.laplacian_toTemperedDistribution`: for `f ∈ W^{2,p}`, `Δf = Σᵢ D²f (bᵢ, bᵢ)`.
* `HasWeakFTaylorSeriesUpTo.fourier_apply_ae_eq`: `𝓕(D^j f (m)) = ∏ᵢ 2πi⟪ξ, mᵢ⟫ 𝓕f` a.e.
* `MemWkp.lintegral_enorm_toFrobenius_sq`: `‖D^j f‖²_{L²} = ∫ (2π‖ξ‖)^{2j} ‖𝓕f(ξ)‖² dξ`, with
  `D^j f` measured pointwise in the Frobenius norm.
* `memSobolev_two_iff_memLp_fourier` (with `memSobolev_two_iff_lintegral_lt_top` and
  `BesselPotentialSpace.enorm_sq_ofMemSobolev_lp` from `Bessel/Inclusion.lean`): for `u ∈ L²`,
  `u ∈ H^s` iff `(1 + ‖ξ‖²)^{s/2} 𝓕u ∈ L²`, and then
  `‖u‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕u(ξ)‖² dξ`.
* `memWkp_two_iff_memSobolev`, `memWkp_two_iff_exists_memSobolev`,
  `memWkp_two_iff_lintegral_fourier_lt_top`: **`W^{k,2}(E; F) = H^k(E; F)`**: for
  `f ∈ L²(E; F)`, `MemWkp volume ⊤ 2 k f ↔ MemSobolev k 2 f`; `memWkp_two_iff_memSobolev_ofReal`
  is the version for real functions (through `memWkp_ofReal_iff`).
* `exists_hasWeakFDeriv_of_lintegral_fourier_lt_top`: Fourier-side `H¹` gives a weak differential
  in `L²`, with `Σᵢ ‖∂_{bᵢ} f‖²_{L²} = ∫ (2π‖ξ‖)² ‖𝓕f(ξ)‖² dξ`.
* `WkpSpace.equivBesselPotentialSpace`: the identity is a continuous `ℝ`-linear equivalence
  `W^{k,2}(E; F) ≃L[ℝ] H^k(E; F)`, with `‖u‖_{H^k} ≤ (√2)^k ‖u‖_{W^{k,2}}` and
  `‖u‖_{W^{k,2}} ≤ (2π)^k ‖u‖_{H^k}`. These come from the exact formulas
  `‖u‖²_{W^{k,2}} = ∫ Σ_{j ≤ k} (2π‖ξ‖)^{2j} ‖𝓕u(ξ)‖² dξ`
  (`WkpSpace.ofReal_norm_sq_eq_lintegral`) and `‖u‖²_{H^k} = ∫ (1 + ‖ξ‖²)^k ‖𝓕u(ξ)‖² dξ`
  (`WkpSpace.ofReal_norm_equivBesselPotentialSpace_sq`), and the elementary inequalities
  `(1 + r²)^k ≤ 2^k Σ_{j ≤ k} (2πr)^{2j}` (`one_add_sq_pow_le`) and
  `Σ_{j ≤ k} (2πr)^{2j} ≤ (2π)^{2k} (1 + r²)^k` (`sum_le_two_pi_pow_mul`).

## Implementation notes

* The converse inclusion `H^k ⊆ W^{k,2}` builds the weak differentials explicitly: with the
  orthonormal basis `b = stdOrthonormalBasis ℝ E`, `D^j f (b_{s₁}, …, b_{s_j})` is the inverse
  Fourier transform of `∏ᵢ 2πi⟪ξ, b_{sᵢ}⟫ 𝓕f`, and `D^j f` is assembled from these values.
* The norms differ by the normalizations: `W^{k,2}` uses the Frobenius norm of `D^j u`, `H^k` the
  Bessel potential `(1 + ‖ξ‖²)^{k/2}` of Mathlib's `2π`-normalized Fourier transform; so the
  equivalence is not an isometry.
* `BesselPotentialSpace` is a complex vector space and `WkpSpace` a real one; the equivalence is
  `ℝ`-linear for the restriction of scalars of `BesselPotentialSpace`.
* The construction in `H^k ⊆ W^{k,2}` and the criteria `hasWeakFDeriv_linearIsometryEquiv_comp`
  are stated so as to avoid unifying the two topologies on spaces of multilinear maps.
-/

open MeasureTheory TopologicalSpace Filter TemperedDistribution FourierTransform
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Laplacian Real RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Weak differentials as iterated distributional derivatives -/

section Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} {k : ℕ} {f : E → F} {D : (j : ℕ) → E → E [×j]→L[ℝ] F}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For a family of weak differentials, `x ↦ D (j + 1) x m` is the weak derivative of
`x ↦ D j x (tail m)` along `m 0` (the form of `HasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply`
with an arbitrary tuple `m`). -/
theorem HasWeakFTaylorSeriesUpTo.hasWeakLineDeriv_apply_tail [OpensMeasurableSpace E]
    {Ω : Opens E}
    (hD : HasWeakFTaylorSeriesUpTo μ Ω k f D) {j : ℕ} (hj : j < k) (m : Fin (j + 1) → E) :
    HasWeakLineDeriv μ Ω (fun x ↦ D j x (Fin.tail m)) (m 0) (fun x ↦ D (j + 1) x m) := by
  have h := ((hD.2 j hj).hasWeakLineDeriv (m 0)).continuousLinearMap_comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) F (Fin.tail m))
  simpa only [ContinuousMultilinearMap.apply_apply, continuousMultilinearCurryLeftEquiv_apply,
    Fin.cons_self_tail] using h

/-- A weak derivative of a function with values in `j`-multilinear maps can be checked on the
values at tuples of vectors of an orthonormal basis. -/
theorem hasWeakLineDeriv_of_forall_apply_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    {Ω : Opens E} {j : ℕ} {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {H K : E → E [×j]→L[ℝ] F} {v : E} (hH : LocallyIntegrableOn H Ω μ)
    (hK : LocallyIntegrableOn K Ω μ)
    (h : ∀ t : Fin j → ι, HasWeakLineDeriv μ Ω (fun x ↦ H x fun i ↦ b (t i)) v
      (fun x ↦ K x fun i ↦ b (t i))) :
    HasWeakLineDeriv μ Ω H v K := by
  refine ⟨hH, hK, fun φ ↦ continuousMultilinearMap_ext_orthonormalBasis b fun t ↦ ?_⟩
  have h1 := (integrable_fderiv_testFunction_smul φ v hH).integrableOn (s := (Ω : Set E))
  have h2 := (TestFunction.integrable_smul φ hK).integrableOn (s := (Ω : Set E))
  have e1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) F
    fun i ↦ b (t i)).integral_comp_comm h1
  have e2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) F
    fun i ↦ b (t i)).integral_comp_comm h2
  simp only [ContinuousMultilinearMap.apply_apply, smul_apply] at e1 e2
  rw [neg_apply, ← e1, ← e2]
  exact (h t).2.2 φ

omit [FiniteDimensional ℝ E] [BorelSpace E] [NormedSpace ℝ F] [CompleteSpace F] in
/-- A real function is in `W^{k,p}` iff its complexification is. -/
theorem memWkp_ofReal_iff [OpensMeasurableSpace E] {Ω : Opens E} {g : E → ℝ} :
    MemWkp μ Ω p k (fun x ↦ (g x : ℂ)) ↔ MemWkp μ Ω p k g :=
  ⟨fun h ↦ by simpa using h.continuousLinearMap_comp Complex.reCLM,
    fun h ↦ h.continuousLinearMap_comp Complex.ofRealCLM⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : E → F} {D : (j : ℕ) → E → E [×j]→L[ℝ] F} [μ.HasTemperateGrowth]
  [IsLocallyFiniteMeasure μ] [Fact (1 ≤ p)]

/-- **Weak differentials are iterated distributional derivatives**: if `D` is a family of weak
differentials of `f` up to order `k` on the whole space, all in `Lᵖ`, then for `j ≤ k`,
`∂^{m} f = D j (m)` as tempered distributions. -/
theorem HasWeakFTaylorSeriesUpTo.iteratedLineDerivOp_toTemperedDistribution
    (hD : HasWeakFTaylorSeriesUpTo μ ⊤ k f D) (hDp : ∀ j ≤ k, MemLp (D j) p μ)
    (hf : MemLp f p μ) :
    ∀ {j : ℕ} (hj : j ≤ k) (m : Fin j → E),
      ∂^{m} (hf.toLp f : 𝓢'(E, F)) = ((memLp_apply_const (hDp j hj) m).toLp _ : 𝓢'(E, F))
  | 0, _, m => by
    rw [LineDeriv.iteratedLineDerivOp_fin_zero]
    congr 1
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp [hD.1 x])
  | j + 1, hj, m => by
    rw [LineDeriv.iteratedLineDerivOp_succ_left,
      hD.iteratedLineDerivOp_toTemperedDistribution hDp hf (j := j) (by omega) (Fin.tail m)]
    exact (hasWeakLineDeriv_iff_lineDerivOp_toTemperedDistribution _ _).1
      (hD.hasWeakLineDeriv_apply_tail (by omega) m)

/-- **Weak differentials are iterated distributional derivatives**: for `f ∈ W^{k,p}(E; F)`,
`1 ≤ p`, and `j ≤ k`, `∂^{m} f = D^j f (m)` as tempered distributions. -/
theorem MemWkp.iteratedLineDerivOp_toTemperedDistribution (h : MemWkp μ ⊤ p k f) {j : ℕ}
    (hj : j ≤ k) (m : Fin j → E) :
    ∂^{m} (h.memLp_top.toLp f : 𝓢'(E, F)) =
      ((memLp_apply_const (h.memLp_weakIteratedFDeriv_top hj) m).toLp _ : 𝓢'(E, F)) :=
  h.hasWeakFTaylorSeriesUpTo.iteratedLineDerivOp_toTemperedDistribution
    (fun _ hi ↦ h.memLp_weakIteratedFDeriv_top hi) _ hj m

/-- **The weak Laplacian**: for `f ∈ W^{2,p}(E; F)`, `1 ≤ p`, and an orthonormal basis `b` of `E`,
the distributional Laplacian of `f` is `Σᵢ D²f (bᵢ, bᵢ)`. -/
theorem MemWkp.laplacian_toTemperedDistribution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.HasTemperateGrowth] [IsLocallyFiniteMeasure μ] {f : E → F}
    (h : MemWkp μ ⊤ p 2 f) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    Δ (h.memLp_top.toLp f : 𝓢'(E, F)) = ∑ i,
      ((memLp_apply_const (h.memLp_weakIteratedFDeriv_top le_rfl) ![b i, b i]).toLp _ :
        𝓢'(E, F)) := by
  rw [laplacian_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← h.iteratedLineDerivOp_toTemperedDistribution le_rfl ![b i, b i],
    LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
    LineDeriv.iteratedLineDerivOp_fin_zero]
  rfl

end Distribution

/-! ### Weak differentials on the Fourier side -/

section Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {k : ℕ} {f : E → F} {D : (j : ℕ) → E → E [×j]→L[ℝ] F}

/-- **Weak differentials on the Fourier side**: if `D` is a family of weak differentials of
`f ∈ L²(E; F)` up to order `k`, all in `L²`, then for `j ≤ k`,
`𝓕(D j (m)) (ξ) = ∏ᵢ 2πi⟪ξ, mᵢ⟫ 𝓕f(ξ)` for a.e. `ξ`. -/
theorem HasWeakFTaylorSeriesUpTo.fourier_apply_ae_eq (hD : HasWeakFTaylorSeriesUpTo volume ⊤ k f D)
    (hDp : ∀ j ≤ k, MemLp (D j) 2) (hf : MemLp f 2) :
    ∀ {j : ℕ} (hj : j ≤ k) (m : Fin j → E),
      ⇑(𝓕 ((memLp_apply_const (hDp j hj) m).toLp _) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ (∏ i, (2 * π * Complex.I * ⟪ξ, m i⟫ : ℂ)) •
          (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ
  | 0, _, m => by
    have h0 : (memLp_apply_const (hDp 0 (Nat.zero_le k)) m).toLp _ = hf.toLp f :=
      MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp [hD.1 x])
    simp only [h0, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    rfl
  | j + 1, hj, m => by
    have h1 := (hasWeakLineDeriv_iff_fourier (memLp_apply_const (hDp j (by omega)) (Fin.tail m))
      (memLp_apply_const (hDp (j + 1) hj) m)).1 (hD.hasWeakLineDeriv_apply_tail (by omega) m)
    have h2 := hD.fourier_apply_ae_eq hDp hf (j := j) (by omega) (Fin.tail m)
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    rw [hξ1, hξ2, smul_smul, Fin.prod_univ_succ]
    rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- `‖x‖ₑ ^ 2` equals the nonnegative extended-real value of `‖x‖ ^ 2`. -/
private theorem enorm_sq_eq_ofReal_norm_sq {G : Type*} [NormedAddCommGroup G] (x : G) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- The squared norm of `(2 * π * Complex.I * t : ℂ)` equals `(2 * π * t) ^ 2`. -/
private theorem norm_fourierSymbol_sq (t : ℝ) :
    ‖(2 * π * Complex.I * t : ℂ)‖ ^ 2 = (2 * π * t) ^ 2 := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Complex.norm_two, Real.norm_of_nonneg Real.pi_pos.le, mul_one, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
/-- `‖∏ i, (2 * π * Complex.I * ⟪ξ, m i⟫ : ℂ)‖ₑ ^ 2` equals the nonnegative extended-real value of
`(∏ i, (2 * π * ⟪ξ, m i⟫) ^ 2)`. -/
private theorem enorm_prod_fourierSymbol_sq {j : ℕ} (ξ : E) (m : Fin j → E) :
    ‖∏ i, (2 * π * Complex.I * ⟪ξ, m i⟫ : ℂ)‖ₑ ^ 2 =
      ENNReal.ofReal (∏ i, (2 * π * ⟪ξ, m i⟫) ^ 2) := by
  rw [enorm_sq_eq_ofReal_norm_sq, norm_prod, ← Finset.prod_pow]
  simp only [norm_fourierSymbol_sq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
/-- `Σᵢ (2π⟪ξ, bᵢ⟫)² = (2π‖ξ‖)²` for an orthonormal basis `b`. -/
theorem sum_inner_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (ξ : E) :
    ∑ l, (2 * π * ⟪ξ, b l⟫) ^ 2 = (2 * π * ‖ξ‖) ^ 2 := by
  simp_rw [mul_pow (2 * π), ← Finset.mul_sum]
  congr 1
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner ξ ξ]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [sq, real_inner_comm (b l) ξ]

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- `Σ_s ∏ᵢ (2π⟪ξ, b_{sᵢ}⟫)² = (2π‖ξ‖)^{2j}` for an orthonormal basis `b`. -/
private theorem sum_prod_inner_sq (ξ : E) (j : ℕ) :
    ∑ s : Fin j → Fin (Module.finrank ℝ E),
      ∏ i, (2 * π * ⟪ξ, stdOrthonormalBasis ℝ E (s i)⟫) ^ 2 = (2 * π * ‖ξ‖) ^ (2 * j) := by
  rw [← Fintype.prod_sum (fun (_ : Fin j) (l : Fin (Module.finrank ℝ E)) ↦
    (2 * π * ⟪ξ, stdOrthonormalBasis ℝ E l⟫) ^ 2), sum_inner_sq, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- **The weak differentials of `f ∈ W^{k,2}` on the Fourier side**: for `j ≤ k`, the squared `L²`
norm of `D^j f`, measured pointwise in the Frobenius norm, is
`∫ (2π‖ξ‖)^{2j} ‖𝓕f(ξ)‖² dξ`. -/
theorem MemWkp.lintegral_enorm_toFrobenius_sq (h : MemWkp volume ⊤ 2 k f) {j : ℕ} (hj : j ≤ k) :
    ∫⁻ x, ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv volume ⊤ j f x)‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * j)) *
        ‖(𝓕 (h.memLp_top.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have hD := h.hasWeakFTaylorSeriesUpTo
  have hDp : ∀ i ≤ k, MemLp (weakIteratedFDeriv volume ⊤ i f) 2 :=
    fun _ hi ↦ h.memLp_weakIteratedFDeriv_top hi
  have hm : ∀ s : Fin j → Fin (Module.finrank ℝ E),
      MemLp (fun x ↦ weakIteratedFDeriv volume ⊤ j f x fun i ↦ b (s i)) 2 :=
    fun s ↦ memLp_apply_const (hDp j hj) _
  have key : ∀ s : Fin j → Fin (Module.finrank ℝ E),
      ∫⁻ x, ‖weakIteratedFDeriv volume ⊤ j f x fun i ↦ b (s i)‖ₑ ^ 2 =
        ∫⁻ ξ, ENNReal.ofReal (∏ i, (2 * π * ⟪ξ, b (s i)⟫) ^ 2) *
          ‖(𝓕 (h.memLp_top.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
    intro s
    have e : ∫⁻ x, ‖(hm s).toLp _ x‖ₑ ^ 2 =
        ∫⁻ x, ‖weakIteratedFDeriv volume ⊤ j f x fun i ↦ b (s i)‖ₑ ^ 2 :=
      lintegral_congr_ae ((hm s).coeFn_toLp.mono fun x hx ↦ by simp only [hx])
    rw [← e, ← lintegral_enorm_fourier_sq]
    refine lintegral_congr_ae ((hD.fourier_apply_ae_eq hDp h.memLp_top hj
      fun i ↦ b (s i)).mono fun ξ hξ ↦ ?_)
    dsimp only at hξ ⊢
    rw [hξ, eNorm_smul, mul_pow, enorm_prod_fourierSymbol_sq]
  simp_rw [enorm_toFrobenius_sq]
  rw [lintegral_finsetSum' _ fun s _ ↦ ((hm s).aestronglyMeasurable.eNorm.pow_const 2)]
  simp_rw [key]
  have hsum : ∫⁻ ξ, ∑ s : Fin j → Fin (Module.finrank ℝ E),
      ENNReal.ofReal (∏ i, (2 * π * ⟪ξ, b (s i)⟫) ^ 2) *
        ‖(𝓕 (h.memLp_top.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 =
      ∑ s : Fin j → Fin (Module.finrank ℝ E), ∫⁻ ξ,
        ENNReal.ofReal (∏ i, (2 * π * ⟪ξ, b (s i)⟫) ^ 2) *
          ‖(𝓕 (h.memLp_top.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
    lintegral_finsetSum' _ fun s _ ↦ by
      have hm : Continuous (fun ξ : E ↦ ∏ i, (2 * π * ⟪ξ, b (s i)⟫) ^ (2 : ℕ)) := by
        fun_prop
      exact hm.measurable.ennreal_ofReal.aemeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 (h.memLp_top.toLp f))).eNorm.pow_const 2)
  rw [← hsum]
  refine lintegral_congr fun ξ ↦ ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
    sum_prod_inner_sq]

/-- **The `W^{k,2}` norm on the Fourier side**: for `f ∈ W^{k,2}(E; F)`,
`Σ_{j ≤ k} ‖D^j f‖²_{L²} = ∫ Σ_{j ≤ k} (2π‖ξ‖)^{2j} ‖𝓕f(ξ)‖² dξ`. -/
theorem MemWkp.sum_lintegral_enorm_toFrobenius_sq (h : MemWkp volume ⊤ 2 k f) :
    ∑ j ∈ Finset.range (k + 1),
      ∫⁻ x, ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv volume ⊤ j f x)‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (∑ j ∈ Finset.range (k + 1), (2 * π * ‖ξ‖) ^ (2 * j)) *
        ‖(𝓕 (h.memLp_top.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  have hsum : ∫⁻ ξ, ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * j)) *
        ‖(𝓕 (h.memLp_top.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 =
      ∑ j ∈ Finset.range (k + 1), ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * j)) *
        ‖(𝓕 (h.memLp_top.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
    lintegral_finsetSum' _ fun j _ ↦ by
      have hm : Continuous (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ (2 * j)) := by fun_prop
      exact hm.measurable.ennreal_ofReal.aemeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 (h.memLp_top.toLp f))).eNorm.pow_const 2)
  rw [Finset.sum_congr rfl fun j hj ↦ h.lintegral_enorm_toFrobenius_sq
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), ← hsum]
  refine lintegral_congr fun ξ ↦ ?_
  rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]

/-! ### `H^s` for `L²` functions on the Fourier side -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
/-- The Bessel weight `(1 + ‖ξ‖²)^{s/2}` has temperate growth. -/
theorem hasTemperateGrowth_besselWeight (s : ℝ) :
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace F] in
omit [InnerProductSpace ℂ F] in
/-- `‖(1 + ‖ξ‖²)^{s/2} y‖² = (1 + ‖ξ‖²)^s ‖y‖²`. -/
theorem enorm_besselWeight_smul_sq [NormedSpace ℂ F] (s : ℝ) (ξ : E) (y : F) :
    ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • y‖ₑ ^ 2 =
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖y‖ₑ ^ 2 := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [eNorm_smul, mul_pow, enorm_sq_eq_ofReal_norm_sq (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ),
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_mul_natCast hpos.le]
  norm_num

/-- **`H^s` on the Fourier side**: an `L²` function `u` is in `H^s` iff
`(1 + ‖ξ‖²)^{s/2} 𝓕u ∈ L²`. -/
theorem memSobolev_two_iff_memLp_fourier {s : ℝ} (u : Lp F 2 (volume : Measure E)) :
    MemSobolev s 2 (u : 𝓢'(E, F)) ↔
      MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 := by
  rw [memSobolev_iff_exists_smulLeftCLM_fourier, Lp.fourier_toTemperedDistribution_eq]
  constructor
  · rintro ⟨g, hg⟩
    exact (Lp.memLp g).ae_eq (ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq
      (hasTemperateGrowth_besselWeight s) hg)
  · intro hv
    exact ⟨hv.toLp _, smulLeftCLM_toTemperedDistribution_eq_of_ae_eq
      (hasTemperateGrowth_besselWeight s) hv.coeFn_toLp⟩

/-! ### Comparison of the weights -/

/-- `(1 : ℝ)` is bounded above by `(2 * π) ^ 2`. -/
private theorem one_le_two_pi_sq : (1 : ℝ) ≤ (2 * π) ^ 2 :=
  one_le_pow₀ (by linarith [Real.two_le_pi])

/-- `(1 + r²)^k ≤ 2^k Σ_{j ≤ k} (2πr)^{2j}`. -/
theorem one_add_sq_pow_le (k : ℕ) (r : ℝ) :
    (1 + r ^ 2) ^ k ≤ 2 ^ k * ∑ j ∈ Finset.range (k + 1), (2 * π * r) ^ (2 * j) := by
  rw [add_comm, add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : (r ^ 2) ^ j ≤ (2 * π * r) ^ (2 * j) := by
    rw [pow_mul, mul_pow, mul_pow ((2 * π) ^ 2)]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two_pi_sq)
  have h2 : ((k.choose j : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k j
  rw [one_pow, mul_one, mul_comm (2 ^ k)]
  exact mul_le_mul h1 h2 (by positivity) (by rw [pow_mul]; positivity)

/-- `Σ_{j ≤ k} (2πr)^{2j} ≤ (2π)^{2k} (1 + r²)^k`. -/
theorem sum_le_two_pi_pow_mul (k : ℕ) (r : ℝ) :
    ∑ j ∈ Finset.range (k + 1), (2 * π * r) ^ (2 * j) ≤ (2 * π) ^ (2 * k) * (1 + r ^ 2) ^ k := by
  rw [add_comm (1 : ℝ), add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have e : (2 * π * r) ^ (2 * j) = ((2 * π) ^ 2) ^ j * (r ^ 2) ^ j := by
    rw [pow_mul, mul_pow, mul_pow]
  have h1 : ((2 * π) ^ 2) ^ j ≤ ((2 * π) ^ 2) ^ k := pow_le_pow_right₀ one_le_two_pi_sq hjk
  have h2 : (1 : ℝ) ≤ (k.choose j : ℕ) := by exact_mod_cast Nat.choose_pos hjk
  rw [e, one_pow, mul_one, pow_mul (2 * π) 2 k]
  calc ((2 * π) ^ 2) ^ j * (r ^ 2) ^ j ≤ ((2 * π) ^ 2) ^ k * ((r ^ 2) ^ j * 1) := by
        rw [mul_one]; gcongr
    _ ≤ ((2 * π) ^ 2) ^ k * ((r ^ 2) ^ j * (k.choose j : ℕ)) := by gcongr

/-! ### `W^{k,2} ⊆ H^k` -/

/-- **`W^{k,2} ⊆ H^k`, Fourier form**: for `f ∈ W^{k,2}(E; F)`,
`∫ (1 + ‖ξ‖²)^k ‖𝓕f(ξ)‖² dξ < ∞`. -/
theorem MemWkp.lintegral_fourier_lt_top (h : MemWkp volume ⊤ 2 k f) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (k : ℝ)) *
      ‖(𝓕 (h.memLp_top.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 < ⊤ := by
  have hfin : ∀ j ≤ k,
      ∫⁻ x, ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv volume ⊤ j f x)‖ₑ ^ 2 < ⊤ :=
    fun j hj ↦ lintegral_enorm_sq_lt_top_of_memLp <|
      ((FrobeniusMultilinear.continuousLinearEquiv E F j).symm :
        (E [×j]→L[ℝ] F) →L[ℝ] FrobeniusMultilinear E F j).comp_memLp'
          (h.memLp_weakIteratedFDeriv_top hj)
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (2 ^ k) *
        (ENNReal.ofReal (∑ j ∈ Finset.range (k + 1), (2 * π * ‖ξ‖) ^ (2 * j)) *
          ‖(𝓕 (h.memLp_top.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) := by
        refine lintegral_mono fun ξ ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast]
        gcongr
        exact one_add_sq_pow_le k ‖ξ‖
    _ < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← h.sum_lintegral_enorm_toFrobenius_sq]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun j hj ↦
          hfin j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))

/-- **`W^{k,2} ⊆ H^k`**: a function in `W^{k,2}(E; F)` is in Mathlib's `H^k = H^{k,2}`. -/
theorem MemWkp.memSobolev (h : MemWkp volume ⊤ 2 k f) :
    MemSobolev (k : ℝ) 2 (h.memLp_top.toLp f : 𝓢'(E, F)) :=
  (memSobolev_two_iff_lintegral_lt_top _).2 h.lintegral_fourier_lt_top

/-! ### `H^k ⊆ W^{k,2}`: construction of the weak differentials -/

section Construction

variable (u : Lp F 2 (volume : Measure E))

local notation "ι" => Fin (Module.finrank ℝ E)
local notation "bE" => stdOrthonormalBasis ℝ E

/-- The Fourier symbol `∏ᵢ 2πi⟪ξ, b_{sᵢ}⟫` of `∂_{b_{s₀}} ⋯ ∂_{b_{s_{j-1}}}`. -/
private def basisSymbol {j : ℕ} (s : Fin j → ι) (ξ : E) : ℂ :=
  ∏ i, (2 * π * Complex.I * ⟪ξ, bE (s i)⟫ : ℂ)

open scoped Classical in
/-- The candidate for `D^j u (b_{s₀}, …, b_{s_{j-1}})`: the inverse Fourier transform of
`basisSymbol s • 𝓕u` when it is in `L²`. -/
private def basisDeriv {j : ℕ} (s : Fin j → ι) : Lp F 2 (volume : Measure E) :=
  if h : MemLp (fun ξ ↦ basisSymbol s ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 then
    𝓕⁻ (h.toLp _) else 0

/-- If the map `fun ξ ↦ basisSymbol s ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ` belongs to
$L^2$, then the underlying function of `(𝓕 (basisDeriv u s) : Lp F 2 (volume : Measure E))` agrees
with the map `fun ξ ↦ basisSymbol s ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ` almost everywhere
with respect to `volume`. -/
private theorem fourier_basisDeriv {j : ℕ} {s : Fin j → ι}
    (h : MemLp (fun ξ ↦ basisSymbol s ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2) :
    ⇑(𝓕 (basisDeriv u s) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ basisSymbol s ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ := by
  rw [basisDeriv, dite_eq_left h, fourier_fourierInv_eq]
  exact h.coeFn_toLp

omit [MeasurableSpace E] [BorelSpace E] in
/-- The norm of `basisSymbol s ξ` is bounded above by `(2 * π * ‖ξ‖) ^ j`. -/
private theorem norm_basisSymbol_le {j : ℕ} (s : Fin j → ι) (ξ : E) :
    ‖basisSymbol s ξ‖ ≤ (2 * π * ‖ξ‖) ^ j := by
  rw [basisSymbol, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans_eq
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hi : |⟪ξ, bE (s i)⟫| ≤ ‖ξ‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [OrthonormalBasis.norm_eq_one, mul_one])
  obtain ⟨h1, h2⟩ := abs_le.1 hi
  rw [norm_fourierSymbol_sq]
  exact sq_le_sq' (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

omit [MeasurableSpace E] [BorelSpace E] in
/-- `basisSymbol (Fin.cons l t : Fin (j + 1) → ι) ξ` equals `(2 * π * Complex.I * ⟪ξ, bE l⟫ : ℂ) *
basisSymbol t ξ`. -/
private theorem basisSymbol_cons {j : ℕ} (l : ι) (t : Fin j → ι) (ξ : E) :
    basisSymbol (Fin.cons l t : Fin (j + 1) → ι) ξ =
      (2 * π * Complex.I * ⟪ξ, bE l⟫ : ℂ) * basisSymbol t ξ := by
  simp only [basisSymbol, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- `basisSymbol s • 𝓕u ∈ L²` for `j ≤ k` when `(1 + ‖ξ‖²)^{k/2} 𝓕u ∈ L²`. -/
private theorem memLp_basisSymbol_smul {k j : ℕ} (hjk : j ≤ k)
    (hv : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2) (s : Fin j → ι) :
    MemLp (fun ξ ↦ basisSymbol s ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 := by
  refine hv.of_le_mul (c := (2 * π) ^ j) ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact (continuous_finsetProd _ fun i _ ↦ by fun_prop).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have h1 : ‖ξ‖ ^ j ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
    calc ‖ξ‖ ^ j = ‖ξ‖ ^ (((2 : ℕ) : ℝ) * ((j : ℝ) / 2)) := by
          rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      _ = (‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) := Real.rpow_natCast_mul (norm_nonneg _) 2 _
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((j : ℝ) / 2) := by gcongr; linarith
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
          refine Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) ?_
          have : (j : ℝ) ≤ k := by exact_mod_cast hjk
          linarith
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    ← mul_assoc]
  gcongr
  exact (norm_basisSymbol_le s ξ).trans (by rw [mul_pow]; gcongr)

/-- The `j`-linear form `m ↦ ∏ᵢ ⟪b_{sᵢ}, mᵢ⟫`. -/
private def basisForm {j : ℕ} (s : Fin j → ι) : E [×j]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap
    fun i ↦ innerSL ℝ (bE (s i))

omit [MeasurableSpace E] [BorelSpace E] in
/-- `basisForm s (fun i ↦ bE (t i))` equals `if s = t then 1 else 0`. -/
private theorem basisForm_apply_basis {j : ℕ} (s t : Fin j → ι) :
    basisForm s (fun i ↦ bE (t i)) = if s = t then 1 else 0 := by
  simp only [basisForm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, innerSL_apply_apply,
    OrthonormalBasis.inner_eq_ite]
  split_ifs with hst
  · subst hst; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hst
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

section LinearIsometryEquiv

/-! Two criteria stated for general value spaces `G₁`, `G₂`: elaborating them directly for spaces
of multilinear maps triggers an expensive unification of the two topologies on `E →L[ℝ] G₁`. -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
  [OpensMeasurableSpace E'] {μ : Measure E'} [IsLocallyFiniteMeasure μ]
  {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂]
  [NormedSpace ℝ G₂] (L : G₂ ≃ₗᵢ[ℝ] (E' →L[ℝ] G₁)) {g : E' → G₁} {h : E' → G₂}

omit [OpensMeasurableSpace E'] in
/-- If `h` belongs to $L^2$ with respect to `μ`, then the map `fun x ↦ L (h x) v` is locally
integrable on `(⊤ : Opens E')` with respect to `μ`. -/
private theorem locallyIntegrableOn_linearIsometryEquiv_comp_apply (hh : MemLp h 2 μ) (v : E') :
    LocallyIntegrableOn (fun x ↦ L (h x) v) (⊤ : Opens E') μ :=
  ((((ContinuousLinearMap.apply ℝ G₁ v).comp L.toLinearIsometry.toContinuousLinearMap).comp_memLp'
    hh).locallyIntegrable one_le_two).locallyIntegrableOn _

/-- Composition with a linear isometry equivalence transports the weak Fréchet derivative. -/
private theorem hasWeakFDeriv_linearIsometryEquiv_comp [CompleteSpace G₁] {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℝ E') (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (H : ∀ l, HasWeakLineDeriv μ ⊤ g (b l) (fun x ↦ L (h x) (b l))) :
    HasWeakFDeriv μ ⊤ g (fun x ↦ L (h x)) := by
  have := Fintype.ofFinite κ
  exact (hasWeakFDeriv_iff_basis b).2 ⟨(hg.locallyIntegrable one_le_two).locallyIntegrableOn _,
      ((L.toLinearIsometry.toContinuousLinearMap.comp_memLp' hh).locallyIntegrable
        one_le_two).locallyIntegrableOn _, H⟩

end LinearIsometryEquiv

/-- The candidate weak differentials, assembled from their values on the basis vectors. -/
private def assembledDeriv (j : ℕ) (x : E) : E [×j]→L[ℝ] F :=
  ∑ s : Fin j → ι,
    ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ E) F (basisForm s) (basisDeriv u s x)

/-- `assembledDeriv u j x (fun i ↦ bE (t i))` equals `basisDeriv u t x`. -/
private theorem assembledDeriv_apply_basis {j : ℕ} (x : E) (t : Fin j → ι) :
    assembledDeriv u j x (fun i ↦ bE (t i)) = basisDeriv u t x := by
  simp only [assembledDeriv, sum_apply,
    ContinuousMultilinearMap.smulRightL_apply, ContinuousMultilinearMap.smulRight_apply,
    basisForm_apply_basis, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- `assembledDeriv u j` belongs to $L^2$. -/
private theorem memLp_assembledDeriv (j : ℕ) : MemLp (assembledDeriv u j) 2 := by
  refine memLp_finsetSum Finset.univ (f := fun s x ↦
    ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ E) F (basisForm s)
      (basisDeriv u s x)) fun s _ ↦ ?_
  exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ E) F
    (basisForm s)).comp_memLp' (Lp.memLp _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- `(Fin.cons (bE l) (fun i ↦ bE (t i)) : Fin (j + 1) → E)` is given pointwise by `fun i ↦ bE
((Fin.cons l t : Fin (j + 1) → ι) i)`. -/
private theorem cons_basis {j : ℕ} (l : ι) (t : Fin j → ι) :
    (Fin.cons (bE l) (fun i ↦ bE (t i)) : Fin (j + 1) → E) =
      fun i ↦ bE ((Fin.cons l t : Fin (j + 1) → ι) i) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

/-- The assembled Sobolev derivative recovers the weak line derivative in each basis direction. -/
private theorem hasWeakLineDeriv_basisDeriv {k j : ℕ} (hjk : j + 1 ≤ k)
    (hv : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2) (l : ι) (t : Fin j → ι) :
    HasWeakLineDeriv volume ⊤ (basisDeriv u t) (bE l) (basisDeriv u (Fin.cons l t)) := by
  refine hasWeakLineDeriv_coeFn_iff_fourier.2 ?_
  filter_upwards [fourier_basisDeriv u (memLp_basisSymbol_smul u (by omega) hv t),
    fourier_basisDeriv u (memLp_basisSymbol_smul u hjk hv (Fin.cons l t))] with ξ h1 h2
  rw [h1, h2, basisSymbol_cons, smul_smul]

/-- The coordinate weak derivatives assemble into a weak Fréchet derivative. -/
private theorem hasWeakFDeriv_assembledDeriv {k j : ℕ} (hjk : j < k)
    (hv : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2) :
    HasWeakFDeriv volume ⊤ (assembledDeriv u j) (fun x ↦
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
        (assembledDeriv u (j + 1) x)) := by
  refine hasWeakFDeriv_linearIsometryEquiv_comp _ (bE).toBasis (memLp_assembledDeriv u j)
    (memLp_assembledDeriv u (j + 1)) fun l ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  refine hasWeakLineDeriv_of_forall_apply_orthonormalBasis bE
    (((memLp_assembledDeriv u j).locallyIntegrable one_le_two).locallyIntegrableOn _)
    (locallyIntegrableOn_linearIsometryEquiv_comp_apply _ (memLp_assembledDeriv u (j + 1)) _)
    fun t ↦ ?_
  have e1 : (fun x ↦ assembledDeriv u j x fun i ↦ bE (t i)) = basisDeriv u t :=
    funext fun x ↦ assembledDeriv_apply_basis u x t
  have e2 : (fun x ↦ continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
      (assembledDeriv u (j + 1) x) (bE l) fun i ↦ bE (t i)) = basisDeriv u (Fin.cons l t) :=
    funext fun x ↦ by
      rw [continuousMultilinearCurryLeftEquiv_apply, cons_basis, assembledDeriv_apply_basis]
  rw [e1, e2]
  exact hasWeakLineDeriv_basisDeriv u hjk hv l t

/-- **`H^k ⊆ W^{k,2}`, Fourier form**: an `L²` function `u` with `(1 + ‖ξ‖²)^{k/2} 𝓕u ∈ L²` is in
`W^{k,2}(E; F)`. -/
theorem memWkp_of_memLp_fourier {k : ℕ}
    (hv : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) •
      (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2) :
    MemWkp volume ⊤ 2 k u := by
  set s₀ : Fin 0 → ι := Fin.elim0
  have h0 : MemLp (fun ξ ↦ basisSymbol s₀ ξ • (𝓕 u : Lp F 2 (volume : Measure E)) ξ) 2 := by
    simpa [basisSymbol] using Lp.memLp (𝓕 u : Lp F 2 (volume : Measure E))
  have hu : basisDeriv u s₀ = u := by
    rw [basisDeriv, dite_eq_left h0]
    have : h0.toLp _ = 𝓕 u :=
      (MemLp.toLp_congr _ (Lp.memLp _) (ae_of_all _ fun ξ ↦ by simp [basisSymbol])).trans
        (Lp.toLp_coeFn _ _)
    rw [this, fourierInv_fourier_eq]
  have hD0 : ∀ x, assembledDeriv u 0 x =
      (continuousMultilinearCurryFin0 ℝ E F).symm (basisDeriv u s₀ x) := fun x ↦ by
    ext m
    rw [show m = fun i ↦ bE (s₀ i) from funext fun i ↦ Fin.elim0 i,
      assembledDeriv_apply_basis]
    simp
  rw [← hu]
  refine ⟨assembledDeriv u, hD0, fun j _ ↦ ?_, fun j hj ↦ hasWeakFDeriv_assembledDeriv u hj hv⟩
  rw [restrict_top_eq]
  exact memLp_assembledDeriv u j

end Construction

/-! ### `W^{k,2}(E; F) = H^k(E; F)` -/

/-- **`H^k ⊆ W^{k,2}`**: an `L²` function in Mathlib's `H^k = H^{k,2}` is in `W^{k,2}(E; F)`. -/
theorem memWkp_of_memSobolev (hf : MemLp f 2) (h : MemSobolev (k : ℝ) 2 (hf.toLp f : 𝓢'(E, F))) :
    MemWkp volume ⊤ 2 k f :=
  (memWkp_of_memLp_fourier _ ((memSobolev_two_iff_memLp_fourier _).1 h)).congr_ae
    (by rw [restrict_top_eq]; exact hf.coeFn_toLp)

/-- **`W^{k,2}(E; F) = H^k(E; F)`**: an `L²` function `f` on `E` with values in a complex Hilbert
space has weak derivatives up to order `k` in `L²` iff it lies in Mathlib's Bessel potential space
`H^k = H^{k,2}`. -/
theorem memWkp_two_iff_memSobolev (hf : MemLp f 2) :
    MemWkp volume ⊤ 2 k f ↔ MemSobolev (k : ℝ) 2 (hf.toLp f : 𝓢'(E, F)) :=
  ⟨fun h ↦ h.memSobolev, memWkp_of_memSobolev hf⟩

/-- **`W^{k,2}(E; F) = H^k(E; F)`**, without assuming `f ∈ L²` (which is part of both sides). -/
theorem memWkp_two_iff_exists_memSobolev :
    MemWkp volume ⊤ 2 k f ↔ ∃ hf : MemLp f 2, MemSobolev (k : ℝ) 2 (hf.toLp f : 𝓢'(E, F)) :=
  ⟨fun h ↦ ⟨h.memLp_top, h.memSobolev⟩, fun ⟨hf, h⟩ ↦ memWkp_of_memSobolev hf h⟩

/-- **`W^{k,2}(E) = H^k(E)` for real functions**: a real `L²` function `g` on `E` is in
`W^{k,2}(E)` iff its complexification lies in Mathlib's `H^k = H^{k,2}`. -/
theorem memWkp_two_iff_memSobolev_ofReal {g : E → ℝ} (hg : MemLp g 2) :
    MemWkp volume ⊤ 2 k g ↔
      MemSobolev (k : ℝ) 2 (hg.ofReal.toLp (fun x ↦ (g x : ℂ)) : 𝓢'(E, ℂ)) := by
  rw [← memWkp_ofReal_iff, memWkp_two_iff_memSobolev]

/-- **`W^{k,2}(E; F)` on the Fourier side**: an `L²` function `f` is in `W^{k,2}(E; F)` iff
`∫ (1 + ‖ξ‖²)^k ‖𝓕f(ξ)‖² dξ < ∞`. -/
theorem memWkp_two_iff_lintegral_fourier_lt_top (hf : MemLp f 2) :
    MemWkp volume ⊤ 2 k f ↔ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (k : ℝ)) *
      ‖(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 < ⊤ := by
  rw [memWkp_two_iff_memSobolev hf, memSobolev_two_iff_lintegral_lt_top]

omit [InnerProductSpace ℂ F] in
/-- `exists_hasWeakFDeriv_of_lintegral_fourier_lt_top` for a function `Ff` that satisfies the two
Fourier identities of `𝓕f`. -/
private theorem exists_hasWeakFDeriv_of_lintegral_lt_top [NormedSpace ℂ F]
    {Ff : E → F} (hFf : MemLp Ff 2)
    (hiff : MemWkp volume ⊤ 2 1 f ↔
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℕ) : ℝ)) * ‖Ff ξ‖ₑ ^ 2 < ⊤)
    (hPl : ∀ {v : E} {g : E → F}, HasWeakLineDeriv volume ⊤ f v g → MemLp g 2 →
      ∫⁻ x, ‖g x‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((2 * π * ⟪ξ, v⟫) ^ 2) * ‖Ff ξ‖ₑ ^ 2)
    (h : ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) * ‖Ff ξ‖ₑ ^ 2 < ⊤)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ Df : E → E →L[ℝ] F, HasWeakFDeriv volume ⊤ f Df ∧ MemLp Df 2 ∧
      ∑ i, ∫⁻ x, ‖Df x (b i)‖ₑ ^ 2 =
        ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) * ‖Ff ξ‖ₑ ^ 2 := by
  have hm : AEMeasurable (fun ξ ↦ ‖Ff ξ‖ₑ ^ 2) volume :=
    hFf.aestronglyMeasurable.eNorm.pow_const 2
  have h1 : MemWkp volume ⊤ 2 1 f := by
    rw [hiff]
    calc _ ≤ ∫⁻ ξ, ENNReal.ofReal 2 * (‖Ff ξ‖ₑ ^ 2 +
          ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) * ‖Ff ξ‖ₑ ^ 2) := by
          refine lintegral_mono fun ξ ↦ ?_
          have h := one_add_sq_pow_le 1 ‖ξ‖
          simp only [pow_one, Finset.sum_range_succ, Finset.range_one,
            Finset.sum_singleton, mul_zero, pow_zero, mul_one] at h
          rw [Nat.cast_one, Real.rpow_one, ← one_add_mul, ← mul_assoc, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity),
            ← ENNReal.ofReal_mul zero_le_two]
          gcongr
      _ < ⊤ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm]
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, h⟩)
          exact lintegral_enorm_sq_lt_top_of_memLp hFf
  obtain ⟨-, Df, hDf, hDp⟩ := memWkp_one_iff.1 h1
  rw [restrict_top_eq] at hDp
  refine ⟨Df, hDf, hDp, ?_⟩
  have key : ∀ i, ∫⁻ x, ‖Df x (b i)‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal ((2 * π * ⟪ξ, b i⟫) ^ 2) * ‖Ff ξ‖ₑ ^ 2 := fun i ↦
    hPl (hDf.hasWeakLineDeriv (b i))
      ((ContinuousLinearMap.apply ℝ F (b i)).comp_memLp' hDp)
  have hsum : ∫⁻ ξ, ∑ i, ENNReal.ofReal ((2 * π * ⟪ξ, b i⟫) ^ 2) * ‖Ff ξ‖ₑ ^ 2 =
      ∑ i, ∫⁻ ξ, ENNReal.ofReal ((2 * π * ⟪ξ, b i⟫) ^ 2) * ‖Ff ξ‖ₑ ^ 2 :=
    lintegral_finsetSum' _ fun i _ ↦ AEMeasurable.mul
      (f := fun ξ ↦ ENNReal.ofReal ((2 * π * ⟪ξ, b i⟫) ^ 2)) (by fun_prop) hm
  simp_rw [key]
  rw [← hsum]
  refine lintegral_congr fun ξ ↦ ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, sum_inner_sq]

/-- **Fourier-side `H¹` gives a weak differential in `L²`**: if `f ∈ L²(E; F)` and
`∫ (2π‖ξ‖)² ‖𝓕f(ξ)‖² dξ < ∞`, then `f` has a weak differential `Df ∈ L²` on `E`, and for every
orthonormal basis `b` of `E`, `Σᵢ ‖Df (bᵢ)‖²_{L²} = ∫ (2π‖ξ‖)² ‖𝓕f(ξ)‖² dξ`. -/
theorem exists_hasWeakFDeriv_of_lintegral_fourier_lt_top (hf : MemLp f 2)
    (h : ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) *
      ‖(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 < ⊤)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∃ Df : E → E →L[ℝ] F, HasWeakFDeriv volume ⊤ f Df ∧ MemLp Df 2 ∧
      ∑ i, ∫⁻ x, ‖Df x (b i)‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2) *
        ‖(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
  exists_hasWeakFDeriv_of_lintegral_lt_top (Lp.memLp _)
    (memWkp_two_iff_lintegral_fourier_lt_top hf) (fun hv hg ↦ hv.lintegral_enorm_sq_eq hf hg) h b

end Fourier

/-! ### The bundled spaces: `W^{k,2}(E; F) ≃ H^k(E; F)` -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {k : ℕ}

namespace WkpSpace

/-- **The `W^{k,2}` norm on the Fourier side**: for `u ∈ W^{k,2}(E; F)`,
`‖u‖² = ∫ Σ_{j ≤ k} (2π‖ξ‖)^{2j} ‖𝓕u(ξ)‖² dξ`. -/
theorem ofReal_norm_sq_eq_lintegral (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (∑ j ∈ Finset.range (k + 1), (2 * π * ‖ξ‖) ^ (2 * j)) *
        ‖(𝓕 (u.memWkp.memLp_top.toLp u) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  rw [← u.memWkp.sum_lintegral_enorm_toFrobenius_sq, norm_sq_eq_sum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ∫⁻ x, ‖FrobeniusMultilinear.toFrobenius
      (weakIteratedFDeriv volume ⊤ j u x)‖ₑ ^ 2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e : ∫⁻ x in ((⊤ : Opens E) : Set E), ‖derivLp j (Nat.lt_succ_iff.1 j.isLt) u x‖ₑ ^ 2 =
      ∫⁻ x in ((⊤ : Opens E) : Set E),
        ‖FrobeniusMultilinear.toFrobenius (weakIteratedFDeriv volume ⊤ j u x)‖ₑ ^ 2 :=
    lintegral_congr_ae ((coeFn_derivLp j (Nat.lt_succ_iff.1 j.isLt) u).mono fun x hx ↦ by
      simp only [hx])
  rw [← enorm_sq_eq_ofReal_norm_sq, ← lintegral_enorm_sq_eq_enorm_sq, e, lintegral_restrict_top]

end WkpSpace

/-- The `L²` class of `u ∈ W^{k,2}(E; F)` for Lebesgue measure, as a linear map. -/
private def toL2ₗ : WkpSpace (volume : Measure E) ⊤ 2 k F →ₗ[ℝ] Lp F 2 (volume : Measure E) where
  toFun u := u.memWkp.memLp_top.toLp u
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_ae_restrict_top (Lp.coeFn_add u.toLp v.toLp))
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_ae_restrict_top (Lp.coeFn_smul c u.toLp))

/-- `toL2ₗ u` equals `u.memWkp.memLp_top.toLp u`. -/
private theorem toL2ₗ_apply (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    toL2ₗ u = u.memWkp.memLp_top.toLp u :=
  rfl

/-- The tempered distribution of the $L^2$ representative belongs to the indicated Sobolev space.
-/
private theorem memSobolev_toL2ₗ (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    MemSobolev (k : ℝ) 2 (toL2ₗ u : 𝓢'(E, F)) :=
  u.memWkp.memSobolev

/-- The `L²` function representing an element of `H^s`, `s ≥ 0`. -/
private def besselToL2 {s : ℝ} (hs : 0 ≤ s) (w : BesselPotentialSpace E F s 2) :
    Lp F 2 (volume : Measure E) :=
  BesselPotentialSpace.besselLp
    (BesselPotentialSpace.ofMemSobolev (w.memSobolev.mono hs) : BesselPotentialSpace E F 0 2)

/-- If `0 ≤ s`, then `(besselToL2 hs w : 𝓢'(E, F))` equals `w.toDistribution`. -/
private theorem toTemperedDistribution_besselToL2 {s : ℝ} (hs : 0 ≤ s)
    (w : BesselPotentialSpace E F s 2) : (besselToL2 hs w : 𝓢'(E, F)) = w.toDistribution := by
  rw [besselToL2, ← BesselPotentialSpace.besselPotential_toDistribution, besselPotential_zero,
    ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistribution_ofMemSobolev]

/-- `W^{k,2}(E; F) ≃ H^k(E; F)` as a linear equivalence. -/
private def equivₗ : WkpSpace (volume : Measure E) ⊤ 2 k F ≃ₗ[ℝ] BesselPotentialSpace E F k 2 where
  toFun u := BesselPotentialSpace.ofMemSobolev (memSobolev_toL2ₗ u)
  invFun w := WkpSpace.ofMemWkp (memWkp_of_memSobolev (Lp.memLp (besselToL2 k.cast_nonneg w))
    (by rw [Lp.toLp_coeFn, toTemperedDistribution_besselToL2]; exact w.memSobolev))
  map_add' u v := BesselPotentialSpace.ext <| by
    rw [BesselPotentialSpace.toDistribution_add, BesselPotentialSpace.toDistribution_ofMemSobolev,
      BesselPotentialSpace.toDistribution_ofMemSobolev,
      BesselPotentialSpace.toDistribution_ofMemSobolev, map_add, coe_lp_add]
  map_smul' c u := BesselPotentialSpace.ext <| by
    have h2 : (c • toL2ₗ u : Lp F 2 (volume : Measure E)) = (c : ℂ) • toL2ₗ u := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_smul c (toL2ₗ u), Lp.coeFn_smul (c : ℂ) (toL2ₗ u)] with x h1 h2
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
    rw [RingHom.id_apply, ← Complex.coe_smul, BesselPotentialSpace.toDistribution_smul,
      BesselPotentialSpace.toDistribution_ofMemSobolev,
      BesselPotentialSpace.toDistribution_ofMemSobolev, map_smul, h2, coe_lp_smul]
  left_inv u := by
    refine WkpSpace.ext (Lp.ext ?_)
    have h1 : besselToL2 k.cast_nonneg (BesselPotentialSpace.ofMemSobolev (memSobolev_toL2ₗ u)) =
        toL2ₗ u :=
      injective_lp_toTemperedDistribution (toTemperedDistribution_besselToL2 _ _)
    refine (WkpSpace.coeFn_ofMemWkp _).trans ?_
    rw [h1, toL2ₗ_apply]
    exact ae_restrict_of_ae u.memWkp.memLp_top.coeFn_toLp
  right_inv w := by
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistribution_ofMemSobolev,
      ← toTemperedDistribution_besselToL2 k.cast_nonneg w]
    congr 1
    rw [toL2ₗ_apply, ← Lp.toLp_coeFn (besselToL2 _ w) (Lp.memLp _)]
    have h := WkpSpace.coeFn_ofMemWkp (μ := (volume : Measure E)) (Ω := ⊤) (p := 2) (k := k)
      (memWkp_of_memSobolev (Lp.memLp (besselToL2 k.cast_nonneg w))
        (by rw [Lp.toLp_coeFn, toTemperedDistribution_besselToL2]; exact w.memSobolev))
    exact MemLp.toLp_congr _ _ (ae_of_ae_restrict_top h)

/-- The nonnegative extended-real value of `‖equivₗ u‖ ^ 2` is the integral `∫⁻ ξ, ENNReal.ofReal
((1 + ‖ξ‖ ^ 2) ^ k) * ‖(𝓕 (u.memWkp.memLp_top.toLp u) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2`. -/
private theorem ofReal_norm_equivₗ_sq (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    ENNReal.ofReal (‖equivₗ u‖ ^ 2) = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ k) *
      ‖(𝓕 (u.memWkp.memLp_top.toLp u) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  rw [← enorm_sq_eq_ofReal_norm_sq]
  simp_rw [← Real.rpow_natCast (1 + ‖_‖ ^ 2) k]
  exact BesselPotentialSpace.enorm_sq_ofMemSobolev_lp _

/-- The norm of `equivₗ u` is bounded above by `√2 ^ k * ‖u‖`. -/
private theorem norm_equivₗ_le (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    ‖equivₗ u‖ ≤ √2 ^ k * ‖u‖ := by
  have h : ENNReal.ofReal (‖equivₗ u‖ ^ 2) ≤ ENNReal.ofReal (2 ^ k * ‖u‖ ^ 2) := by
    rw [ofReal_norm_equivₗ_sq, ENNReal.ofReal_mul (by positivity),
      WkpSpace.ofReal_norm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact one_add_sq_pow_le k ‖ξ‖
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rwa [mul_pow, ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt zero_le_two]

/-- The norm of `u` is bounded above by `(2 * π) ^ k * ‖equivₗ u‖`. -/
private theorem norm_le_norm_equivₗ (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    ‖u‖ ≤ (2 * π) ^ k * ‖equivₗ u‖ := by
  have h : ENNReal.ofReal (‖u‖ ^ 2) ≤ ENNReal.ofReal ((2 * π) ^ (2 * k) * ‖equivₗ u‖ ^ 2) := by
    rw [WkpSpace.ofReal_norm_sq_eq_lintegral, ENNReal.ofReal_mul (by positivity),
      ofReal_norm_equivₗ_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact sum_le_two_pi_pow_mul k ‖ξ‖
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rwa [mul_pow, ← pow_mul, mul_comm k]

namespace WkpSpace

variable (F k) in
/-- **`W^{k,2}(E; F) ≃ H^k(E; F)`**: for a complex Hilbert space `F`, the weak-derivative Sobolev
space `W^{k,2}(E; F)` and the Bessel potential space `H^k(E; F)` (Mathlib's `MemSobolev k 2`)
consist of the same `L²` functions; the identity is a continuous `ℝ`-linear equivalence, with
`‖u‖_{H^k} ≤ (√2)^k ‖u‖_{W^{k,2}}` (`WkpSpace.norm_equivBesselPotentialSpace_le`) and
`‖u‖_{W^{k,2}} ≤ (2π)^k ‖u‖_{H^k}` (`WkpSpace.norm_le_norm_equivBesselPotentialSpace`). -/
def equivBesselPotentialSpace :
    WkpSpace (volume : Measure E) ⊤ 2 k F ≃L[ℝ] BesselPotentialSpace E F k 2 :=
  equivₗ.toContinuousLinearEquivOfBounds (√2 ^ k) ((2 * π) ^ k) norm_equivₗ_le
    fun w ↦ by simpa using norm_le_norm_equivₗ (equivₗ.symm w)

/-- `u ∈ W^{k,2}(E; F)` and its image in `H^k(E; F)` are the same tempered distribution. -/
theorem toDistribution_equivBesselPotentialSpace (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    (equivBesselPotentialSpace F k u).toDistribution = (u.memWkp.memLp_top.toLp u : 𝓢'(E, F)) :=
  rfl

/-- `w ∈ H^k(E; F)` and its preimage in `W^{k,2}(E; F)` are the same tempered distribution. -/
theorem toDistribution_equivBesselPotentialSpace_symm (w : BesselPotentialSpace E F k 2) :
    (((equivBesselPotentialSpace F k).symm w).memWkp.memLp_top.toLp _ : 𝓢'(E, F)) =
      w.toDistribution := by
  have h := congrArg BesselPotentialSpace.toDistribution
    ((equivBesselPotentialSpace F k).apply_symm_apply w)
  rwa [toDistribution_equivBesselPotentialSpace] at h

/-- `‖u‖_{H^k} ≤ (√2)^k ‖u‖_{W^{k,2}}`. -/
theorem norm_equivBesselPotentialSpace_le (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    ‖equivBesselPotentialSpace F k u‖ ≤ √2 ^ k * ‖u‖ :=
  norm_equivₗ_le u

/-- `‖u‖_{W^{k,2}} ≤ (2π)^k ‖u‖_{H^k}`. -/
theorem norm_le_norm_equivBesselPotentialSpace (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    ‖u‖ ≤ (2 * π) ^ k * ‖equivBesselPotentialSpace F k u‖ :=
  norm_le_norm_equivₗ u

/-- **The norm of `H^k` on the Fourier side**, for the image of `u ∈ W^{k,2}(E; F)`:
`‖u‖²_{H^k} = ∫ (1 + ‖ξ‖²)^k ‖𝓕u(ξ)‖² dξ`. -/
theorem ofReal_norm_equivBesselPotentialSpace_sq (u : WkpSpace (volume : Measure E) ⊤ 2 k F) :
    ENNReal.ofReal (‖equivBesselPotentialSpace F k u‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ k) *
        ‖(𝓕 (u.memWkp.memLp_top.toLp u) : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 :=
  ofReal_norm_equivₗ_sq u

end WkpSpace

end Bundled

end PDEResLib

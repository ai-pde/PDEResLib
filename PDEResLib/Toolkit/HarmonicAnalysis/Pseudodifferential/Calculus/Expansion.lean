import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.DoubleSymbol
import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.OscillatoryRules

/-!
# The asymptotic expansion of oscillatory integrals

For a double symbol `A(x, ξ; y, η)` of order `m` this file proves the expansion

`∬ e^{−2πi y·η} A(x, ξ; y, η) dy dη ∼ ∑ₖ (1/k!) (Tᵏ A)(x, ξ; 0, 0)`, `T = (2πi)⁻¹ ∂_y·∂_η`,

where the difference to the sum over `k < N` is a symbol of order `m − N`.

## Main definitions

* `crossDeriv`: the operator `T` on functions of `(y, η)`.
* `paramCrossDeriv`: the operator `T` on functions with parameters.

## Main results

* `IsAmplitude.oscIntegral_smul_snd_eq`: the formula
  `Φ_B(t) = B(0, 0) + ∫₀ᵗ Φ_{TB}(s) ds` for `Φ_B(t) = ∬ e^{−2πi y·η} B(y, tη) dy dη`.
* `IsDoubleSymbol.isSymbolFamily_oscIntegral_sub_sum`: the **asymptotic expansion**.

## Implementation notes

By the formula for `Φ_B`, the `k`-th derivative of `Φ_B` is `Φ_{TᵏB}`. The expansion is Taylor's
formula for the function `Φ_B` of one variable, between `t = 0` and `t = 1`.
-/

open MeasureTheory Filter
open scoped ContDiff Topology Real RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {ι P E H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {m M : ℝ}

/-! ### The operator `T` -/

/-- The operator `T B = (2πi)⁻¹ ∑ᵢ ∂_{yᵢ} ∂_{ηᵢ} B` on functions of `(y, η)`. -/
def crossDeriv (B : E × E → H) (q : E × E) : H :=
  (2 * π * Complex.I)⁻¹ • ∑ i, fderiv ℝ
    (fun r ↦ fderiv ℝ B r (0, stdOrthonormalBasis ℝ E i)) q (stdOrthonormalBasis ℝ E i, 0)

/-- The operator `T` in the variables `(y, η)` for functions with a parameter `p`. -/
def paramCrossDeriv (A : P × (E × E) → H) (z : P × (E × E)) : H :=
  (2 * π * Complex.I)⁻¹ • ∑ i, fderiv ℝ
    (fun w ↦ fderiv ℝ A w (0, (0, stdOrthonormalBasis ℝ E i))) z (0, (stdOrthonormalBasis ℝ E i, 0))

/-- Multiplication by the constant `(2πi)⁻¹` as a real linear map. -/
private def mulInv (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] : H →L[ℝ] H :=
  ((2 * π * Complex.I : ℂ)⁻¹ • ContinuousLinearMap.id ℂ H).restrictScalars ℝ

/-- `T` preserves smooth functions on `E × E`. -/
theorem contDiff_crossDeriv {B : E × E → H} (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (crossDeriv B) :=
  contDiff_const.smul (ContDiff.sum fun _ _ ↦
    contDiff_fderiv_apply_const (contDiff_fderiv_apply_const hB _) _)

/-- The iterates of `T` preserve smooth functions on `E × E`. -/
theorem contDiff_crossDeriv_iterate {B : E × E → H} (hB : ContDiff ℝ ∞ B) (k : ℕ) :
    ContDiff ℝ ∞ (crossDeriv^[k] B) := by
  induction k with
  | zero => exact hB
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_crossDeriv ih

/-- `T` preserves smoothness. -/
theorem contDiff_paramCrossDeriv {A : P × (E × E) → H} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (paramCrossDeriv A) :=
  contDiff_const.smul (ContDiff.sum fun _ _ ↦
    contDiff_fderiv_apply_const (contDiff_fderiv_apply_const hA _) _)

/-- The iterates of `T` preserve smoothness. -/
theorem contDiff_paramCrossDeriv_iterate {A : P × (E × E) → H} (hA : ContDiff ℝ ∞ A) (k : ℕ) :
    ContDiff ℝ ∞ (paramCrossDeriv^[k] A) := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_paramCrossDeriv ih

/-- For a fixed parameter, `paramCrossDeriv` is `crossDeriv`. -/
theorem crossDeriv_prodMk {A : P × (E × E) → H} (hA : ContDiff ℝ ∞ A) (p : P) :
    (crossDeriv fun q ↦ A (p, q)) = fun q ↦ paramCrossDeriv A (p, q) := by
  have h (f : P × (E × E) → H) (hf : ContDiff ℝ ∞ f) (q u : E × E) :
      fderiv ℝ (fun q ↦ f (p, q)) q u = fderiv ℝ f (p, q) (0, u) := by
    have h1 := ((hf.differentiable (by simp) (p, q)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_right p q)).fderiv
    exact congrArg (fun T ↦ T u) h1
  ext q
  simp only [crossDeriv, paramCrossDeriv, h A hA, h _ (contDiff_fderiv_apply_const hA _)]

/-- For a fixed parameter, the iterates of `paramCrossDeriv` are those of `crossDeriv`. -/
theorem crossDeriv_iterate_prodMk {A : P × (E × E) → H} (hA : ContDiff ℝ ∞ A) (p : P) (k : ℕ) :
    crossDeriv^[k] (fun q ↦ A (p, q)) = fun q ↦ paramCrossDeriv^[k] A (p, q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      crossDeriv_prodMk (contDiff_paramCrossDeriv_iterate hA k)]
    simp only [Function.iterate_succ_apply']

/-- `T` commutes with the derivatives `Dⁿ` in fixed directions. -/
theorem paramCrossDeriv_iteratedFDeriv {A : P × (E × E) → H} (hA : ContDiff ℝ ∞ A) {n : ℕ}
    (V : Fin n → P × (E × E)) : (paramCrossDeriv fun z ↦ iteratedFDeriv ℝ n A z V)
      = fun z ↦ iteratedFDeriv ℝ n (paramCrossDeriv A) z V := by
  have h1 (u z : P × (E × E)) := fderiv_iteratedFDeriv_apply hA V u z
  have h2 (i) := contDiff_fderiv_apply_const
    (contDiff_fderiv_apply_const hA (0, ((0 : E), stdOrthonormalBasis ℝ E i)))
    (0, (stdOrthonormalBasis ℝ E i, (0 : E)))
  ext z
  have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h3 : iteratedFDeriv ℝ n (paramCrossDeriv A) z = (2 * π * Complex.I)⁻¹ • ∑ i,
      iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ
        (fun w ↦ fderiv ℝ A w (0, ((0 : E), stdOrthonormalBasis ℝ E i))) z
          (0, (stdOrthonormalBasis ℝ E i, (0 : E)))) z := by
    rw [← iteratedFDeriv_fun_sum_apply fun i _ ↦ (h2 i).contDiffAt.of_le hn]
    exact iteratedFDeriv_const_smul_apply' (a := (2 * π * Complex.I : ℂ)⁻¹)
      ((ContDiff.sum fun i (_ : i ∈ Finset.univ) ↦ h2 i).contDiffAt.of_le hn)
  rw [h3]
  simp only [paramCrossDeriv, h1, fderiv_iteratedFDeriv_apply (contDiff_fderiv_apply_const hA _) V,
    smul_apply, sum_apply]

/-- The iterates of `T` commute with the derivatives `Dⁿ` in fixed directions. -/
theorem paramCrossDeriv_iterate_iteratedFDeriv {A : P × (E × E) → H} (hA : ContDiff ℝ ∞ A) {n : ℕ}
    (V : Fin n → P × (E × E)) (k : ℕ) : paramCrossDeriv^[k] (fun z ↦ iteratedFDeriv ℝ n A z V)
      = fun z ↦ iteratedFDeriv ℝ n (paramCrossDeriv^[k] A) z V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      paramCrossDeriv_iteratedFDeriv (contDiff_paramCrossDeriv_iterate hA k)]
    simp only [Function.iterate_succ_apply']

/-- `T` is linear on finite sums of smooth functions. -/
theorem paramCrossDeriv_smul_sum {κ : Type*} {s : Finset κ} {A : κ → P × (E × E) → H}
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (c : ℂ) :
    (paramCrossDeriv fun z ↦ c • ∑ j ∈ s, A j z)
      = fun z ↦ c • ∑ j ∈ s, paramCrossDeriv (A j) z := by
  have h1 {f : κ → P × (E × E) → H} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (z u : P × (E × E)) :
      fderiv ℝ (fun z ↦ c • ∑ j ∈ s, f j z) z u = c • ∑ j ∈ s, fderiv ℝ (f j) z u := by
    have h2 (j) : HasFDerivAt (f j) (fderiv ℝ (f j) z) z :=
      ((hf j).differentiable (by simp) z).hasFDerivAt
    have h3 : HasFDerivAt (fun z ↦ c • ∑ j ∈ s, f j z) (c • ∑ j ∈ s, fderiv ℝ (f j) z) z :=
      (HasFDerivAt.fun_sum fun j (_ : j ∈ s) ↦ h2 j).const_smul c
    rw [h3.fderiv, smul_apply, sum_apply]
  ext z
  simp only [paramCrossDeriv, h1 hA, h1 fun j ↦ contDiff_fderiv_apply_const (hA j) _]
  rw [← Finset.smul_sum, Finset.sum_comm, smul_comm, Finset.smul_sum]

/-- The iterates of `T` are linear on finite sums of smooth functions. -/
theorem paramCrossDeriv_iterate_smul_sum {κ : Type*} {s : Finset κ} {A : κ → P × (E × E) → H}
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (c : ℂ) (k : ℕ) :
    paramCrossDeriv^[k] (fun z ↦ c • ∑ j ∈ s, A j z)
      = fun z ↦ c • ∑ j ∈ s, paramCrossDeriv^[k] (A j) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      paramCrossDeriv_smul_sum fun j ↦ contDiff_paramCrossDeriv_iterate (hA j) k]
    simp only [Function.iterate_succ_apply']

/-- `T` lowers the order of double symbols by one. -/
theorem IsDoubleSymbol.paramCrossDeriv {A : ι → (E × E) × (E × E) → H} (hA : IsDoubleSymbol m A) :
    IsDoubleSymbol (m - 1) fun i ↦ paramCrossDeriv (A i) :=
  (IsDoubleSymbol.sum fun j (_ : j ∈ Finset.univ) ↦
    (hA.fderiv_snd (stdOrthonormalBasis ℝ E j)).fderiv_fst (stdOrthonormalBasis ℝ E j)).clm_comp
      (mulInv H)

/-- The iterates of `T` lower the order of double symbols. -/
theorem IsDoubleSymbol.paramCrossDeriv_iterate {A : ι → (E × E) × (E × E) → H}
    (hA : IsDoubleSymbol m A) (k : ℕ) :
    IsDoubleSymbol (m - k) fun i ↦ PDEResLib.paramCrossDeriv^[k] (A i) := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have h := ih.paramCrossDeriv
    push_cast
    rwa [← sub_sub]

namespace IsAmplitude

variable {B : E × E → H}

/-- `T` preserves amplitudes. -/
protected theorem crossDeriv (hB : IsAmplitude M fun _ : Unit ↦ B) :
    IsAmplitude M fun _ : Unit ↦ crossDeriv B :=
  HasSymbolBounds.clm_comp (mulInv H) (HasSymbolBounds.sum fun i (_ : i ∈ Finset.univ) ↦
    IsAmplitude.fderiv_apply (hB.fderiv_apply (0, stdOrthonormalBasis ℝ E i))
      (stdOrthonormalBasis ℝ E i, 0)) fun _ ↦ pairBracket_rpow_nonneg _ _

/-- The linear map `(y, η) ↦ (y, tη)`. -/
private def scaleSnd (t : ℝ) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.id ℝ E).prodMap (t • ContinuousLinearMap.id ℝ E)

omit [FiniteDimensional ℝ E] in
/-- The functions `B(y, tη)` with `0 ≤ t ≤ 1` are amplitudes, uniformly in `t`. -/
theorem comp_smul_snd (hB : IsAmplitude M fun _ : Unit ↦ B) (hM : 0 ≤ M) {a : ℝ} (ha : a ≤ 1) :
    IsAmplitude M fun (t : Set.Icc 0 a) q ↦ B (q.1, (t : ℝ) • q.2) := by
  have h1 (t : Set.Icc 0 a) (x : E) : ‖(t : ℝ) • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (t.property.2.trans ha)
  refine (HasSymbolBounds.reindex hB fun _ : Set.Icc 0 a ↦ ()).comp_clm
    (fun q ↦ pairBracket_rpow_nonneg _ _) (fun t ↦ scaleSnd (t : ℝ)) (A := 1) (fun t q ↦ ?_)
    zero_le_one fun t q v ↦ ?_
  · have h2 : pairBracket (q.1, (t : ℝ) • q.2) ≤ pairBracket q := by
      refine abs_le_of_sq_le_sq' ?_ (pairBracket_pos _).le |>.2
      rw [pairBracket_sq, pairBracket_sq]
      gcongr
      exact h1 t _
    have h3 := (pairBracket_pos (q.1, (t : ℝ) • q.2)).le
    rw [one_mul]
    exact Real.rpow_le_rpow h3 h2 hM
  · rw [one_mul]
    exact max_le_max le_rfl (h1 t _)

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace H]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace H] in
/-- A derivative in the direction `(0, η)` in terms of an orthonormal basis. -/
private theorem fderiv_apply_snd_eq_sum (B : E × E → H) (r : E × E) (η : E) :
    fderiv ℝ B r (0, η)
      = ∑ i, ⟪stdOrthonormalBasis ℝ E i, η⟫ • fderiv ℝ B r (0, stdOrthonormalBasis ℝ E i) := by
  have h2 : ((0 : E), η)
      = ∑ i, ⟪stdOrthonormalBasis ℝ E i, η⟫ • ((0 : E), stdOrthonormalBasis ℝ E i) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, (stdOrthonormalBasis ℝ E).sum_repr' η]
  conv_lhs => rw [h2, map_sum]
  simp only [map_smul]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace H] in
/-- The derivatives `∂_η B(y, tη) η` of `t ↦ B(y, tη)`, for `0 ≤ t ≤ a ≤ 1`, are amplitudes. -/
private theorem fderiv_smul_snd (hB : IsAmplitude M fun _ : Unit ↦ B) (hM : 0 ≤ M) {a : ℝ}
    (ha : a ≤ 1) : IsAmplitude (1 + M) fun (s : Set.Icc 0 a) q ↦
      fderiv ℝ B (q.1, (s : ℝ) • q.2) (0, q.2) := by
  have h : (fun (s : Set.Icc 0 a) (q : E × E) ↦ fderiv ℝ B (q.1, (s : ℝ) • q.2) (0, q.2))
      = fun (s : Set.Icc 0 a) q ↦ ∑ i, ⟪stdOrthonormalBasis ℝ E i, q.2⟫
        • fderiv ℝ B (q.1, (s : ℝ) • q.2) (0, stdOrthonormalBasis ℝ E i) :=
    funext fun s ↦ funext fun q ↦ fderiv_apply_snd_eq_sum B _ _
  rw [h]
  exact HasSymbolBounds.sum fun i _ ↦ IsAmplitude.clm_smul
    ((hB.fderiv_apply (0, stdOrthonormalBasis ℝ E i)).comp_smul_snd hM ha)
    ((innerSL ℝ (stdOrthonormalBasis ℝ E i)).comp (ContinuousLinearMap.snd ℝ E E))

/-- The derivative of `t ↦ B(y, tη)` has the oscillatory integral of `(TB)(y, tη)`. -/
private theorem oscIntegral_fderiv_smul_snd (hB : IsAmplitude M fun _ : Unit ↦ B) (hM : 0 ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (oscIntegral fun q ↦ fderiv ℝ B (q.1, s • q.2) (0, q.2))
      = oscIntegral fun q ↦ crossDeriv B (q.1, s • q.2) := by
  let b := stdOrthonormalBasis ℝ E
  -- The functions `∂_{ηᵢ} B(y, sη)`.
  let C (i) (q : E × E) : H := fderiv ℝ B (q.1, s • q.2) (0, b i)
  have hC (i) : IsAmplitude M fun _ : Unit ↦ C i :=
    HasSymbolBounds.reindex ((hB.fderiv_apply (0, b i)).comp_smul_snd hM le_rfl) fun _ ↦ ⟨s, hs⟩
  have h3 (i) : IsAmplitude (1 + M) fun _ : Unit ↦ fun q ↦ ⟪b i, q.2⟫ • C i q :=
    (hC i).clm_smul ((innerSL ℝ (b i)).comp (ContinuousLinearMap.snd ℝ E E))
  have h4 (i) (q : E × E) : fderiv ℝ (C i) q (b i, 0)
      = fderiv ℝ (fun r ↦ fderiv ℝ B r (0, b i)) (q.1, s • q.2) (b i, 0) := by
    have h5 := (((contDiff_fderiv_apply_const (hB.contDiff ()) (0, b i)).differentiable (by simp)
      (scaleSnd s q)).hasFDerivAt.comp q
      (ContinuousLinearMap.hasFDerivAt (scaleSnd (E := E) s))).fderiv
    have h6 : scaleSnd s (b i, 0) = (b i, 0) := by simp [scaleSnd]
    refine (congrArg (fun T ↦ T (b i, 0)) h5).trans ?_
    exact congrArg (fderiv ℝ (fun r ↦ fderiv ℝ B r (0, b i)) (q.1, s • q.2)) h6
  have h5 (i) := (hC i).fderiv_apply (b i, 0)
  have h7 : (fun q : E × E ↦ fderiv ℝ B (q.1, s • q.2) (0, q.2))
      = fun q ↦ ∑ i, ⟪b i, q.2⟫ • C i q := funext fun q ↦ fderiv_apply_snd_eq_sum B _ _
  rw [h7]
  refine (IsAmplitude.oscIntegral_sum (B := fun i _ q ↦ ⟪b i, q.2⟫ • C i q)
    (fun i _ ↦ h3 i) ()).trans ?_
  simp only [oscIntegral_inner_smul (hC _)]
  rw [← Finset.smul_sum, ← IsAmplitude.oscIntegral_sum (fun i _ ↦ h5 i) (),
    ← IsAmplitude.oscIntegral_smul (HasSymbolBounds.sum fun i _ ↦ h5 i) _ ()]
  simp only [h4]
  rfl

/-- **The derivative of `Φ_B(t) = ∬ e^{−2πi y·η} B(y, tη) dy dη`** is `Φ_{TB}`, in integrated
form. -/
theorem oscIntegral_smul_snd_eq (hB : IsAmplitude M fun _ : Unit ↦ B) (hM : 0 ≤ M) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ oscIntegral fun q ↦ crossDeriv B (q.1, s • q.2)) volume 0 t ∧
      (oscIntegral fun q ↦ B (q.1, t • q.2))
        = B 0 + ∫ s in (0 : ℝ)..t, oscIntegral fun q ↦ crossDeriv B (q.1, s • q.2) := by
  have hBs := hB.contDiff ()
  have hscale : ContDiff ℝ ∞ fun z : (E × E) × ℝ ↦ (z.1.1, z.2 • z.1.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  have hTs : ContDiff ℝ ∞ fun z : (E × E) × ℝ ↦ crossDeriv B (z.1.1, z.2 • z.1.2) :=
    (hB.crossDeriv.contDiff ()).comp hscale
  have h1 := (oscIntegral_intervalIntegral (B := fun s q ↦ crossDeriv B (q.1, s • q.2)) ht.1
    (hB.crossDeriv.comp_smul_snd hM ht.2) hTs).1
  refine ⟨h1, ?_⟩
  -- The derivative in `s`, as a family of amplitudes.
  have hE := hB.fderiv_smul_snd hM ht.2
  have hEs : ContDiff ℝ ∞ fun z : (E × E) × ℝ ↦ fderiv ℝ B (z.1.1, z.2 • z.1.2) (0, z.1.2) :=
    ((hBs.fderiv_right (m := ∞) (by simp)).comp hscale).clm_apply
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_fst))
  have h2 := (oscIntegral_intervalIntegral
    (B := fun s q ↦ fderiv ℝ B (q.1, s • q.2) (0, q.2)) ht.1 hE hEs).2
  have h3 (q : E × E) : ∫ s in (0 : ℝ)..t, fderiv ℝ B (q.1, s • q.2) (0, q.2)
      = B (q.1, t • q.2) - B (q.1, 0) := by
    have h4 (s : ℝ) : HasDerivAt (fun s : ℝ ↦ B (q.1, s • q.2))
        (fderiv ℝ B (q.1, s • q.2) (0, q.2)) s := by
      simpa using hasDerivAt_comp_line hBs (q.1, 0) (0, q.2) s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h4 s)]
    · simp
    · exact (hEs.continuous.comp (Continuous.prodMk_right q)).intervalIntegrable _ _
  have h4 (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      IsAmplitude M fun _ : Unit ↦ fun q : E × E ↦ B (q.1, s • q.2) :=
    HasSymbolBounds.reindex (hB.comp_smul_snd hM le_rfl) fun _ ↦ ⟨s, hs⟩
  have h5 : IsAmplitude M fun _ : Unit ↦ fun q : E × E ↦ B (q.1, 0) := by
    simpa using h4 0 ⟨le_rfl, zero_le_one⟩
  have h6 := IsAmplitude.oscIntegral_add h5
    (HasSymbolBounds.sub (h4 t ht) h5 fun q ↦ pairBracket_rpow_nonneg _ _) ()
  simp only [add_sub_cancel] at h6
  simp only [h3] at h2
  rw [h6, h2, oscIntegral_comp_fst (C := fun y ↦ B (y, 0)) h5]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  exact hB.oscIntegral_fderiv_smul_snd hM ⟨hs.1, hs.2.trans ht.2⟩

/-- **Taylor's formula** for `Φ_B(t) = ∬ e^{−2πi y·η} B(y, tη) dy dη`: a bound for the functions
`Φ_{TᴺB}` on `[0, 1]` bounds the remainder of order `N`. -/
theorem norm_oscIntegral_sub_sum_le (hB : IsAmplitude M fun _ : Unit ↦ B) (hM : 0 ≤ M) (N : ℕ)
    {c : ℝ} (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖oscIntegral fun q ↦ crossDeriv^[N] B (q.1, s • q.2)‖ ≤ c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(oscIntegral fun q ↦ B (q.1, t • q.2))
      - ∑ k ∈ Finset.range N, (t ^ k / k.factorial) • crossDeriv^[k] B 0‖ ≤ c := by
  induction N generalizing B t with
  | zero => simpa using hc t ht
  | succ N ih =>
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc t ht)
    obtain ⟨hI, h1⟩ := hB.oscIntegral_smul_snd_eq hM ht
    let S (s : ℝ) : H := ∑ k ∈ Finset.range N, (s ^ k / k.factorial) • crossDeriv^[k + 1] B 0
    have hS (k : ℕ) : IntervalIntegrable
        (fun s : ℝ ↦ (s ^ k / k.factorial) • crossDeriv^[k + 1] B 0) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 : ∫ s in (0 : ℝ)..t, S s = ∑ k ∈ Finset.range N,
        (t ^ (k + 1) / (k + 1).factorial) • crossDeriv^[k + 1] B 0 := by
      simp only [S]
      rw [intervalIntegral.integral_finsetSum fun k _ ↦ hS k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow,
        Nat.factorial_succ]
      congr 1
      push_cast
      rw [zero_pow k.succ_ne_zero, sub_zero, div_div]
    have hSi : IntervalIntegrable S volume 0 t := Continuous.intervalIntegrable (by fun_prop) _ _
    have h3 : (oscIntegral fun q ↦ B (q.1, t • q.2))
        - ∑ k ∈ Finset.range (N + 1), (t ^ k / k.factorial) • crossDeriv^[k] B 0
          = ∫ s in (0 : ℝ)..t, ((oscIntegral fun q ↦ crossDeriv B (q.1, s • q.2)) - S s) := by
      rw [intervalIntegral.integral_sub hI hSi, h2, h1, Finset.sum_range_succ']
      simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_smul]
      abel
    rw [h3]
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := c)
      (f := fun s ↦ (oscIntegral fun q ↦ crossDeriv B (q.1, s • q.2)) - S s) fun s hs ↦ by
        rw [Set.uIoc_of_le ht.1] at hs
        exact ih hB.crossDeriv hc ⟨hs.1.le, hs.2.trans ht.2⟩
    refine h4.trans ?_
    rw [sub_zero, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right hc0 ht.2

end IsAmplitude

/-! ### The expansion -/

/-- **Asymptotic expansion.** For a double symbol `A` of order `m`, the oscillatory integral of `A`
minus the sum of `(1/k!) (Tᵏ A)(x, ξ; 0, 0)` over `k < N` is a symbol of order `m − N`. -/
theorem IsDoubleSymbol.isSymbolFamily_oscIntegral_sub_sum [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace H] {A : ι → (E × E) × (E × E) → H} (hA : IsDoubleSymbol m A) (N : ℕ) :
    IsSymbolFamily 1 0 (m - N) fun i p ↦ (oscIntegral fun q ↦ A i (p, q))
      - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • PDEResLib.paramCrossDeriv^[k] (A i) (p, 0) := by
  have hw (m : ℝ) (p : E × E) : 0 ≤ bracket p.2 ^ m := bracket_rpow_nonneg _ _
  have hwc (m : ℝ) : Continuous fun p : E × E ↦ bracket p.2 ^ m :=
    (contDiff_bracket_rpow m).continuous.comp continuous_snd
  have hAs (i : ι) := hA.contDiff i
  have hTs (i : ι) (k : ℕ) := contDiff_paramCrossDeriv_iterate (hAs i) k
  have hterm (i : ι) (k : ℕ) : ContDiff ℝ ∞ fun p : E × E ↦
      (k.factorial : ℝ)⁻¹ • PDEResLib.paramCrossDeriv^[k] (A i) (p, 0) :=
    contDiff_const.smul ((hTs i k).comp (contDiff_id.prodMk contDiff_const))
  have hS := hA.isSymbolFamily_oscIntegral
  -- The oscillatory integrals of `TᴺA(x, ξ; y, sη)` are symbols of order `m − N`.
  have hN := (hA.paramCrossDeriv_iterate N).comp_smul_snd
  refine ⟨fun i ↦ (hS.contDiff i).sub (ContDiff.sum fun k _ ↦ hterm i k), fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hN.isSymbolFamily_oscIntegral.bound n
  refine ⟨C, fun i p v ↦ ?_⟩
  have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  let V : Fin n → (E × E) × (E × E) := fun j ↦ (v j, 0)
  let B : E × E → H := fun q ↦ iteratedFDeriv ℝ n (A i) (p, q) V
  obtain ⟨M, hM, hP⟩ := (hA.reindex fun _ : Unit ↦ i).isParamAmplitude
  have hB : IsAmplitude M fun _ : Unit ↦ B :=
    (hP.iteratedFDeriv_apply (hw m) V).isAmplitude (hw m) (p := fun _ ↦ p) fun _ ↦ le_rfl
  have hTB (k : ℕ) : crossDeriv^[k] B
      = fun q ↦ iteratedFDeriv ℝ n (PDEResLib.paramCrossDeriv^[k] (A i)) (p, q) V := by
    have h1 := crossDeriv_iterate_prodMk (contDiff_iteratedFDeriv_apply_const (hAs i) V) p k
    rw [paramCrossDeriv_iterate_iteratedFDeriv (hAs i)] at h1
    exact h1
  have h1 : iteratedFDeriv ℝ n (fun p ↦ (oscIntegral fun q ↦ A i (p, q))
      - ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • PDEResLib.paramCrossDeriv^[k] (A i) (p, 0)) p v
      = (oscIntegral fun q ↦ B (q.1, (1 : ℝ) • q.2))
        - ∑ k ∈ Finset.range N, ((1 : ℝ) ^ k / k.factorial) • crossDeriv^[k] B 0 := by
    have h2 := iteratedFDeriv_sub_apply ((hS.contDiff i).contDiffAt.of_le hn (x := p))
      ((ContDiff.sum fun k (_ : k ∈ Finset.range N) ↦ hterm i k).contDiffAt.of_le hn)
    refine (congrArg (fun T ↦ T v) h2).trans ?_
    rw [sub_apply, hP.iteratedFDeriv_oscIntegral_apply (hw m) (hwc m),
      iteratedFDeriv_fun_sum_apply fun k _ ↦ (hterm i k).contDiffAt.of_le hn, sum_apply]
    simp only [one_smul, one_pow, one_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h3 : iteratedFDeriv ℝ n (fun p : E × E ↦ (k.factorial : ℝ)⁻¹
        • PDEResLib.paramCrossDeriv^[k] (A i) (p, 0)) p = (k.factorial : ℝ)⁻¹
          • iteratedFDeriv ℝ n (fun p ↦ PDEResLib.paramCrossDeriv^[k] (A i) (p, 0)) p :=
      iteratedFDeriv_const_smul_apply'
        (((hTs i k).comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le hn)
    rw [h3, smul_apply, iteratedFDeriv_prodMk_left (hTs i k), hTB]
    rfl
  rw [h1]
  refine hB.norm_oscIntegral_sub_sum_le hM N (fun s hs ↦ ?_) ⟨zero_le_one, le_rfl⟩
  refine le_trans (le_of_eq ?_) (hC (i, ⟨s, hs⟩) p v)
  obtain ⟨M', -, hP'⟩ := (hN.reindex fun _ : Unit ↦ (i, ⟨s, hs⟩)).isParamAmplitude
  rw [hP'.iteratedFDeriv_oscIntegral_apply (hw _) (hwc _), hTB]
  refine congrArg (fun f : E × E → H ↦ ‖oscIntegral f‖) (funext fun q ↦ ?_)
  -- Both sides are derivatives of the same function of `p`.
  have h2 := congrArg (fun T ↦ T v) (iteratedFDeriv_prodMk_left (hTs i N) n p (q.1, s • q.2))
  have h3 := congrArg (fun T ↦ T v) (iteratedFDeriv_prodMk_left (hN.contDiff (i, ⟨s, hs⟩)) n p q)
  exact h2.symm.trans h3

end PDEResLib

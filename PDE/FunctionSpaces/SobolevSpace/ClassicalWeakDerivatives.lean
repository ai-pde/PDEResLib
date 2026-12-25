import PDE.FunctionSpaces.SobolevSpace.BoundedDomainSmoothElements

/-!
# Weak derivatives of `Cᵏ` functions are the classical ones

For `φ ∈ Cⁿ(ℝᵈ)` and an ordered multi-index `s : Fin n → Fin d`, the classical derivative along
`s` is `iterDerivAlong φ s x = Dⁿφ(x)[e_{s 0}, …, e_{s (n−1)}]` (so `∂_{s 0}` is the *outermost*
derivative, by `iteratedFDeriv_succ_apply_left`).

The main result `Sobolev.integral_mul_iterDerivAlong_eq` is the `n`-fold integration by parts
against a test function `ψ ∈ C_c^∞(U)` on an open set `U`:
`∫_U φ ∂ˢψ = (−1)ⁿ ∫_U ψ ∂^{s ∘ rev} φ`.
Each integration by parts moves the outermost derivative of `ψ` onto `φ`, where it becomes the
innermost one, so the order of differentiation is reversed (`s ∘ Fin.rev`); for the multi-index
`α` this is the same `D^α` (for `C²` functions the two orders agree by symmetry of the second
derivative, `Sobolev.iterDerivAlong_rev_two`; for constant `s` they agree trivially).

Consequently (`Sobolev.isWeakMultiDerivU_contClass_iter`) the weak derivative of the class of a
`Cⁿ` function along `s` on `U` is the class of its classical derivative along `s ∘ rev`, i.e. the
weak derivatives of a `Cᵏ` function up to order `k` coincide with the classical ones.
-/

open MeasureTheory Set
open scoped ENNReal
open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)}

/-- The classical derivative of `φ` along the ordered multi-index `s : Fin n → Fin d`:
`Dⁿφ(x)[e_{s 0}, …, e_{s (n-1)}]`. -/
noncomputable def iterDerivAlong {n : ℕ} (φ : (Fin d → ℝ) → ℝ) (s : Fin n → Fin d)
    (x : Fin d → ℝ) : ℝ :=
  iteratedFDeriv ℝ n φ x (unitSeq s)

theorem iterDerivAlong_zero (φ : (Fin d → ℝ) → ℝ) (s : Fin 0 → Fin d) (x : Fin d → ℝ) :
    iterDerivAlong φ s x = φ x := by
  simp [iterDerivAlong, iteratedFDeriv_zero_apply]

theorem iterDerivAlong_one (φ : (Fin d → ℝ) → ℝ) (s : Fin 1 → Fin d) (x : Fin d → ℝ) :
    iterDerivAlong φ s x = fderiv ℝ φ x (Pi.single (s 0) 1) := by
  simp [iterDerivAlong, iteratedFDeriv_one_apply, unitSeq]

theorem iterDerivAlong_eq_derivAlong (φ : (Fin d → ℝ) → ℝ) (s : Fin 1 → Fin d) :
    iterDerivAlong φ s = derivAlong φ s := rfl

theorem contDiff_iterDerivAlong {m n : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ (m + n) φ)
    (s : Fin n → Fin d) : ContDiff ℝ m (iterDerivAlong φ s) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin d → ℝ) ℝ (unitSeq s)).contDiff.comp
    (hφ.iteratedFDeriv_right (by exact_mod_cast le_rfl))

theorem continuous_iterDerivAlong {n : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ n φ)
    (s : Fin n → Fin d) : Continuous (iterDerivAlong φ s) :=
  (contDiff_iterDerivAlong (m := 0) (by simpa using hφ) s).continuous

/-- **Left peeling**: `∂ˢφ = ∂_{s 0} (∂^{tail s} φ)` (the first entry is the outermost derivative). -/
theorem iterDerivAlong_succ_left {n : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ (n + 1) φ)
    (s : Fin (n + 1) → Fin d) (x : Fin d → ℝ) :
    iterDerivAlong φ s x = fderiv ℝ (iterDerivAlong φ (Fin.tail s)) x (Pi.single (s 0) 1) := by
  unfold iterDerivAlong
  rw [iteratedFDeriv_succ_apply_left]
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n φ) x :=
    (hφ.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin d → ℝ) ℝ
    (unitSeq (Fin.tail s))).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have e : (fun y => iteratedFDeriv ℝ n φ y (unitSeq (Fin.tail s))) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin d → ℝ) ℝ (unitSeq (Fin.tail s))) ∘
        iteratedFDeriv ℝ n φ := rfl
  rw [e, h]
  rfl

/-- **Right peeling**: `∂ˢφ = ∂^{init s} (∂_{s (last n)} φ)` (the last entry is the innermost
derivative). -/
theorem iterDerivAlong_succ_right {n : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ (n + 1) φ)
    (s : Fin (n + 1) → Fin d) (x : Fin d → ℝ) :
    iterDerivAlong φ s x =
      iterDerivAlong (fun y => fderiv ℝ φ y (Pi.single (s (Fin.last n)) 1)) (Fin.init s) x := by
  unfold iterDerivAlong
  rw [iteratedFDeriv_succ_apply_right]
  have hfd : ContDiffAt ℝ n (fderiv ℝ φ) x :=
    (hφ.fderiv_right (by exact_mod_cast le_rfl)).contDiffAt
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single (s (Fin.last n)) (1 : ℝ))) hfd le_rfl
  have e : (fun y => fderiv ℝ φ y (Pi.single (s (Fin.last n)) 1)) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (s (Fin.last n)) (1 : ℝ))) ∘ fderiv ℝ φ := rfl
  rw [e, hcomp]
  rfl

theorem init_comp_rev {n : ℕ} (s : Fin (n + 1) → Fin d) :
    Fin.init (s ∘ Fin.rev) = Fin.tail s ∘ Fin.rev := by
  funext i
  simp [Fin.init, Fin.tail, Function.comp, Fin.rev_castSucc]

/-- The classical derivative of a test function along `s` is again a test function. -/
theorem iterDerivAlong_mem_Cc_inftyU {n : ℕ} {ψ : (Fin d → ℝ) → ℝ} (hψ : ψ ∈ Cc_inftyU d U)
    (s : Fin n → Fin d) : iterDerivAlong ψ s ∈ Cc_inftyU d U :=
  FderivCcinfty s hψ

/-- **`n`-fold integration by parts against a test function**: for `φ ∈ Cⁿ` and
`ψ ∈ C_c^∞(U)`, `∫_U φ ∂ˢψ = (−1)ⁿ ∫_U ψ ∂^{s ∘ rev} φ`. -/
theorem integral_mul_iterDerivAlong_eq (hU : IsOpen U) :
    ∀ (n : ℕ) {φ : (Fin d → ℝ) → ℝ}, ContDiff ℝ n φ → ∀ (s : Fin n → Fin d)
      {ψ : (Fin d → ℝ) → ℝ}, ψ ∈ Cc_inftyU d U →
      ∫ x, φ x * iterDerivAlong ψ s x ∂(μU d U) =
        (-1 : ℝ) ^ n * ∫ x, ψ x * iterDerivAlong φ (s ∘ Fin.rev) x ∂(μU d U) := by
  intro n
  induction n with
  | zero =>
    intro φ _ s ψ _
    simp only [iterDerivAlong_zero, pow_zero, one_mul]
    congr 1; funext x; ring
  | succ n ih =>
    intro φ hφ s ψ hψ
    have hψtop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := hψ.2.2
    have hψn : ContDiff ℝ (n + 1) ψ := hψtop.of_le (by exact_mod_cast le_top)
    -- the test function `Ψ = ∂^{tail s} ψ`
    set Ψ : (Fin d → ℝ) → ℝ := iterDerivAlong ψ (Fin.tail s) with hΨdef
    have hΨ : Ψ ∈ Cc_inftyU d U := iterDerivAlong_mem_Cc_inftyU hψ (Fin.tail s)
    have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.2.2.of_le (by exact_mod_cast le_top)
    -- `∂_{s 0} φ`, a `Cⁿ` function
    set φ₁ : (Fin d → ℝ) → ℝ := fun y => fderiv ℝ φ y (Pi.single (s 0) 1) with hφ₁def
    have hφ₁ : ContDiff ℝ n φ₁ :=
      (hφ.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    -- the derivative of `Ψ` along `e_{s 0}` is a test function
    have hDΨ : (fun x => fderiv ℝ Ψ x (Pi.single (s 0) 1)) ∈ Cc_inftyU d U := by
      have := iterDerivAlong_mem_Cc_inftyU hΨ (fun _ : Fin 1 => s 0)
      have e : (fun x => fderiv ℝ Ψ x (Pi.single (s 0) 1)) =
          iterDerivAlong Ψ (fun _ : Fin 1 => s 0) := by
        funext x; rw [iterDerivAlong_one]
      rw [e]; exact this
    -- step 1: peel the outermost derivative of `ψ`
    have step1 : ∫ x, φ x * iterDerivAlong ψ s x ∂(μU d U) =
        ∫ x, φ x * fderiv ℝ Ψ x (Pi.single (s 0) 1) ∂(μU d U) := by
      congr 1; funext x; rw [iterDerivAlong_succ_left hψn s x]
    -- step 2: one integration by parts
    have step2 : ∫ x, φ x * fderiv ℝ Ψ x (Pi.single (s 0) 1) ∂(μU d U) =
        - ∫ x, φ₁ x * Ψ x ∂(μU d U) := by
      have h1 : ∫ x, φ x * fderiv ℝ Ψ x (Pi.single (s 0) 1) ∂(μU d U) =
          ∫ x, φ x * fderiv ℝ Ψ x (Pi.single (s 0) 1) ∂volume := by
        have := integral_muU_eq_volume_of_Cc hU hDΨ φ
        simp only [smul_eq_mul] at this
        rw [show (fun x => φ x * fderiv ℝ Ψ x (Pi.single (s 0) 1)) =
            fun x => fderiv ℝ Ψ x (Pi.single (s 0) 1) * φ x from funext fun x => mul_comm _ _]
        exact this
      have h2 : ∫ x, φ x * fderiv ℝ Ψ x (Pi.single (s 0) 1) ∂volume =
          - ∫ x, fderiv ℝ φ x (Pi.single (s 0) 1) * Ψ x ∂volume :=
        integral_mul_dirDeriv_eq_neg hU hφ1.contDiffOn hΨ1 hΨ.1 hΨ.2.1 _
      have h3 : ∫ x, φ₁ x * Ψ x ∂(μU d U) = ∫ x, fderiv ℝ φ x (Pi.single (s 0) 1) * Ψ x ∂volume := by
        have := integral_muU_eq_volume_of_Cc hU hΨ φ₁
        simp only [smul_eq_mul] at this
        rw [show (fun x => φ₁ x * Ψ x) = fun x => Ψ x * φ₁ x from funext fun x => mul_comm _ _, this]
      rw [h1, h2, h3]
    -- step 3: induction hypothesis for `φ₁` along `tail s`
    have step3 := ih hφ₁ (Fin.tail s) hψ
    -- step 4: identify `∂^{tail s ∘ rev} φ₁ = ∂^{s ∘ rev} φ`
    have step4 : ∀ x, iterDerivAlong φ₁ (Fin.tail s ∘ Fin.rev) x =
        iterDerivAlong φ (s ∘ Fin.rev) x := by
      intro x
      rw [iterDerivAlong_succ_right hφ (s ∘ Fin.rev) x, init_comp_rev]
      have hl : (s ∘ Fin.rev) (Fin.last n) = s 0 := by simp [Function.comp, Fin.rev_last]
      rw [hl]
    rw [step1, step2, step3]
    simp only [step4, pow_succ]
    ring

/-- For `C²` functions the two differentiation orders agree (symmetry of the second derivative). -/
theorem iterDerivAlong_rev_two {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (s : Fin 2 → Fin d)
    (x : Fin d → ℝ) : iterDerivAlong φ (s ∘ Fin.rev) x = iterDerivAlong φ s x := by
  have hsym : IsSymmSndFDerivAt ℝ φ x :=
    hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  simp only [iterDerivAlong, iteratedFDeriv_two_apply, unitSeq, Function.comp]
  have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [h0, h1]
  exact hsym _ _

/-- **Weak derivatives of a `Cⁿ` function are classical**: on an open set `U`, the weak
derivative of the class of `φ ∈ Cⁿ` along `s` is the class of the classical derivative along
`s ∘ rev` (the same multi-index, with the differentiation order reversed). -/
theorem isWeakMultiDerivU_contClass_iter (hU : IsOpen U) {n : ℕ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ n φ) (s : Fin n → Fin d) :
    IsWeakMultiDerivU U s (contClass (U := U) hφ.continuous)
      (contClass (U := U) (continuous_iterDerivAlong hφ (s ∘ Fin.rev))) := by
  intro ψ hψ
  have h := integral_mul_iterDerivAlong_eq hU n hφ s hψ
  calc ∫ x, (contClass (U := U) hφ.continuous : (Fin d → ℝ) → ℝ) x •
          (iteratedFDeriv ℝ n ψ x) (unitSeq s) ∂μU d U
      = ∫ x, φ x * iterDerivAlong ψ s x ∂μU d U := by
        refine integral_congr_ae ((contClass_coe hφ.continuous).mono fun x hx => ?_)
        dsimp only; rw [hx, smul_eq_mul]; rfl
    _ = (-1 : ℝ) ^ n * ∫ x, ψ x * iterDerivAlong φ (s ∘ Fin.rev) x ∂μU d U := h
    _ = (-1 : ℝ) ^ n • ∫ x, ψ x •
          (contClass (U := U) (continuous_iterDerivAlong hφ (s ∘ Fin.rev)) : (Fin d → ℝ) → ℝ) x
          ∂μU d U := by
        rw [smul_eq_mul]; congr 1
        refine integral_congr_ae
          ((contClass_coe (continuous_iterDerivAlong hφ (s ∘ Fin.rev))).mono fun x hx => ?_)
        dsimp only; rw [hx, smul_eq_mul]

/-- The weak derivatives of a `Cᵏ` function of every order `n ≤ k` exist and are classical. -/
theorem isWeakMultiDerivU_contClass_of_le (hU : IsOpen U) {k : ℕ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ k φ) {n : ℕ} (hn : n ≤ k) (s : Fin n → Fin d) :
    IsWeakMultiDerivU U s (contClass (U := U) hφ.continuous)
      (contClass (U := U)
        (continuous_iterDerivAlong (hφ.of_le (by exact_mod_cast hn)) (s ∘ Fin.rev))) :=
  isWeakMultiDerivU_contClass_iter hU (hφ.of_le (by exact_mod_cast hn)) s

end Sobolev

import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Symbols.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Examples of symbols

The basic examples of symbols in the classes `S^m_{ρ,δ}`.

## Main results

* `hasSymbolBounds_of_hasCompactSupport`: smooth functions with compact support.
* `isSymbol_const`: constants have order `0`.
* `isSymbol_of_bounded_iteratedFDeriv`: functions of `x` with bounded derivatives have order `0`.
* `isSymbol_bracket_rpow`: `⟨ξ⟩^m` is a symbol of order `m`.
* `isSymbol_prod_inner_smul`: `⟪v₁, ξ⟫ ⋯ ⟪v_k, ξ⟫ c(x)` is a symbol of order `k` if the derivatives
  of `c` are bounded. Sums of these are the symbols of differential operators.
* `SchwartzMap.isSymbol_snd`: a Schwartz function of `ξ` is a symbol of every order. In particular
  this holds for smooth functions of `ξ` with compact support.
* `IsSymbol.scalarSymbol`: a scalar symbol times the identity is a symbol.
-/

open scoped ContDiff SchwartzMap

noncomputable section

namespace PDEResLib

variable {ι X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Constants and linear maps -/

/-- Constant functions satisfy symbol bounds with weight `1`, for all seminorms. -/
theorem hasSymbolBounds_const (p : X → Seminorm ℝ X) {c : ι → F} {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ C) :
    HasSymbolBounds (fun _ ↦ 1) p fun i _ ↦ c i := by
  refine ⟨fun i ↦ contDiff_const, fun n ↦ ⟨C, fun i x v ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hc i
  · rw [iteratedFDeriv_const_of_ne hn.ne']
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hc i)
    have h1 : 0 ≤ ∏ j, p x (v j) := Finset.prod_nonneg fun j _ ↦ apply_nonneg _ _
    simpa using mul_nonneg h0 h1

/-- Continuous linear maps `L i` satisfy symbol bounds with weight `w` if `‖L i x‖ ≤ C w(x)` and
`‖L i v‖ ≤ C w(x) p_x(v)`. -/
theorem hasSymbolBounds_clm {w : X → ℝ} {p : X → Seminorm ℝ X} (L : ι → X →L[ℝ] F) {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ x, 0 ≤ w x) (h0 : ∀ i x, ‖L i x‖ ≤ C * w x)
    (h1 : ∀ i x v, ‖L i v‖ ≤ C * w x * p x v) : HasSymbolBounds w p fun i x ↦ L i x := by
  refine ⟨fun i ↦ (L i).contDiff, fun n ↦ ⟨C, fun i x v ↦ ?_⟩⟩
  match n with
  | 0 => simpa using h0 i x
  | 1 =>
    rw [iteratedFDeriv_one_apply]
    simpa using h1 i x (v 0)
  | n + 2 =>
    have h2 : fderiv ℝ (fun x ↦ L i x) = fun _ ↦ L i := funext fun x ↦ (L i).fderiv
    rw [iteratedFDeriv_succ_apply_right, h2, iteratedFDeriv_const_of_ne n.succ_ne_zero]
    have h3 : 0 ≤ ∏ j, p x (v j) := Finset.prod_nonneg fun j _ ↦ apply_nonneg _ _
    simpa using mul_nonneg (mul_nonneg hC (hw x)) h3

/-- A smooth function with compact support satisfies symbol bounds with every continuous positive
weight. -/
theorem hasSymbolBounds_of_hasCompactSupport {A : X → F} (hA : ContDiff ℝ ∞ A)
    (hc : HasCompactSupport A) {w : X → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 < w x) :
    HasSymbolBounds w (fun _ ↦ normSeminorm ℝ X) fun _ : ι ↦ A := by
  refine ⟨fun _ ↦ hA, fun n ↦ ?_⟩
  have h1 : Continuous fun x ↦ (w x)⁻¹ • iteratedFDeriv ℝ n A x :=
    (hw.inv₀ fun x ↦ (hw0 x).ne').smul (hA.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  have h0 : HasCompactSupport (iteratedFDeriv ℝ n A) := hc.iteratedFDeriv n
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support
    (h0.mono fun x hx h ↦ hx (by simp only [h, smul_zero]))
  refine ⟨C, fun _ x v ↦ ((iteratedFDeriv ℝ n A x).le_opNorm v).trans ?_⟩
  have h2 := hC x
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (hw0 x).le, inv_mul_le_iff₀ (hw0 x), mul_comm] at h2
  simp only [coe_normSeminorm]
  gcongr

/-! ### Powers of the bracket -/

section Bracket

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The seminorm `⟨ξ⟩⁻¹ ‖v‖` at the point `ξ`. -/
def bracketSeminorm (ξ : E) : Seminorm ℝ E :=
  Seminorm.of (fun v ↦ (bracket ξ)⁻¹ * ‖v‖)
    (fun u v ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le u v) (inv_nonneg.2 (bracket_pos ξ).le))
    fun c v ↦ by
      rw [norm_smul]
      ring

/-- The value of `bracketSeminorm`. -/
theorem bracketSeminorm_apply (ξ v : E) : bracketSeminorm ξ v = (bracket ξ)⁻¹ * ‖v‖ := rfl

/-- The function `1 + ‖ξ‖²` has symbol bounds of weight `⟨ξ⟩²`. -/
private theorem hasSymbolBounds_one_add_norm_sq :
    HasSymbolBounds (fun ξ : E ↦ bracket ξ ^ 2) bracketSeminorm
      fun (_ : Unit) ξ ↦ 1 + ‖ξ‖ ^ 2 := by
  have hb (ξ : E) := bracket_pos ξ
  have hid : HasSymbolBounds (bracket : E → ℝ) bracketSeminorm fun (_ : Unit) ξ ↦ ξ :=
    hasSymbolBounds_clm (fun _ ↦ ContinuousLinearMap.id ℝ E) zero_le_one (fun ξ ↦ (hb ξ).le)
      (fun _ ξ ↦ by simpa using norm_le_bracket ξ) fun _ ξ v ↦ by
        simp [bracketSeminorm_apply, (hb ξ).ne']
  have h1 := hid.bilinear (innerSL ℝ) hid (fun ξ ↦ (hb ξ).le) fun ξ ↦ (hb ξ).le
  have h2 := (hasSymbolBounds_const (ι := Unit) (bracketSeminorm (E := E)) (c := fun _ ↦ (1 : ℝ))
    (C := 1) (by simp)).mono_weight (fun _ ↦ zero_le_one) (A := 1) (w₁ := fun ξ ↦ bracket ξ ^ 2)
    fun ξ ↦ (one_le_pow₀ (one_le_bracket ξ)).trans_eq (one_mul _).symm
  have h3 (ξ : E) : innerSL ℝ ξ ξ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ
  simp only [← pow_two, h3] at h1
  exact h2.add h1

/-- The function `⟨ξ⟩^m` has symbol bounds of weight `⟨ξ⟩^m` with respect to `⟨ξ⟩⁻¹ ‖v‖`: every
derivative gains one power of `⟨ξ⟩`. -/
theorem hasSymbolBounds_bracket_rpow (m : ℝ) :
    HasSymbolBounds (fun ξ : E ↦ bracket ξ ^ m) bracketSeminorm
      fun (_ : Unit) ξ ↦ bracket ξ ^ m := by
  refine ⟨fun _ ↦ contDiff_bracket_rpow m, fun n ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hasSymbolBounds_one_add_norm_sq (E := E).exists_bound
    (fun ξ ↦ sq_nonneg _) n
  let φ : ℝ → ℝ := fun t ↦ t ^ (m / 2)
  have hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0) := fun t ht ↦
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt
  let D := ∑ k ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ k φ 1‖
  refine ⟨n.factorial * D * (C * n) ^ n, fun _ ξ v ↦ ?_⟩
  have hξ := bracket_pos ξ
  -- At the point `ξ`, normalize `1 + ‖η‖²` by its value there.
  let f : E → ℝ := fun η ↦ (bracket ξ ^ 2)⁻¹ • (1 + ‖η‖ ^ 2)
  have hf0 : ContDiff ℝ ∞ fun η : E ↦ 1 + ‖η‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
  have hf : ContDiff ℝ ∞ f := hf0.const_smul _
  have hfξ : f ξ = 1 := by
    simp only [f, smul_eq_mul, ← bracket_sq]
    exact inv_mul_cancel₀ (by positivity)
  have h1 : (fun η : E ↦ bracket η ^ m) = fun η ↦ bracket ξ ^ m • φ (f η) := by
    ext η
    simp only [φ, f, smul_eq_mul]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      ← bracket_sq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hξ.le,
      ← Real.rpow_mul (bracket_pos η).le]
    have h2 : ((2 : ℕ) : ℝ) * (m / 2) = m := by
      push_cast
      ring
    rw [h2, mul_inv_cancel_left₀ (bracket_rpow_pos ξ m).ne']
  have hfpos (η : E) : f η ∈ Set.Ioi (0 : ℝ) := by
    simp only [f, smul_eq_mul, Set.mem_Ioi]
    positivity
  have h3 := norm_iteratedFDeriv_comp_apply_le (φ := φ) (f := f) (x := ξ) (n := n) (D := D)
    (p := bracketSeminorm ξ) isOpen_Ioi hφ hf hfpos hC1 (fun k hk ↦ ?_) (fun k _ hk v ↦ ?_) v
  · have hφf : ContDiff ℝ ∞ fun η ↦ φ (f η) := hφ.comp_contDiff hf hfpos
    rw [h1, iteratedFDeriv_const_smul_apply' (hφf.contDiffAt.of_le
      (by exact_mod_cast le_top)), smul_apply, norm_smul,
      Real.norm_of_nonneg (bracket_rpow_nonneg ξ m)]
    exact (mul_le_mul_of_nonneg_left h3 (bracket_rpow_nonneg ξ m)).trans_eq (by ring)
  · rw [hfξ]
    exact Finset.single_le_sum (f := fun k ↦ ‖iteratedFDeriv ℝ k φ 1‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · simp only [f]
    rw [iteratedFDeriv_const_smul_apply' (hf0.contDiffAt.of_le (by exact_mod_cast le_top)),
      smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    exact (hC k hk () ξ v).trans_eq (by ring)

/-! ### Symbols -/

variable {ρ δ m : ℝ}

/-- Constants are symbols of order `0`. -/
theorem isSymbol_const (c : F) : IsSymbol ρ δ 0 fun _ : E × E ↦ c :=
  isSymbol_iff_family.2 <| by
    simpa only [IsSymbolFamily, Real.rpow_zero] using
      hasSymbolBounds_const _ (c := fun _ : Unit ↦ c) fun _ ↦ le_rfl

/-- A smooth function of `x` with bounded derivatives is a symbol of order `0` and type
`(ρ, 0)`. -/
theorem isSymbol_of_bounded_iteratedFDeriv {c : E → F} (hc : ContDiff ℝ ∞ c)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ C) :
    IsSymbol ρ 0 0 fun z : E × E ↦ c z.1 := by
  have h : HasSymbolBounds (fun _ : E ↦ 1) (fun _ ↦ normSeminorm ℝ E) fun _ : Unit ↦ c := by
    refine ⟨fun _ ↦ hc, fun n ↦ (hb n).imp fun C hC _ x v ↦ ?_⟩
    refine ((iteratedFDeriv ℝ n c x).le_opNorm v).trans ?_
    simp only [mul_one, coe_normSeminorm]
    gcongr
    exact hC x
  refine isSymbol_iff_family.2 (h.comp_clm (fun _ ↦ zero_le_one)
    (fun _ ↦ ContinuousLinearMap.fst ℝ E E) (A := 1) (by simp) zero_le_one fun _ z v ↦ ?_)
  have := bracket_rpow_nonneg z.2 (-ρ)
  simp only [symbolSeminorm_apply, Real.rpow_zero, one_mul, coe_normSeminorm,
    ContinuousLinearMap.coe_fst']
  exact le_add_of_nonneg_right (by positivity)

/-- A function of `ξ` with symbol bounds on `E` is a symbol of type `(1, 0)`. -/
theorem isSymbol_of_hasSymbolBounds_snd {f : E → F}
    (hf : HasSymbolBounds (fun ξ : E ↦ bracket ξ ^ m) bracketSeminorm fun _ : Unit ↦ f) :
    IsSymbol 1 0 m fun z : E × E ↦ f z.2 := by
  refine isSymbol_iff_family.2 (hf.comp_clm (fun ξ ↦ bracket_rpow_nonneg ξ m)
    (fun _ ↦ ContinuousLinearMap.snd ℝ E E) (A := 1) (by simp) zero_le_one fun _ z v ↦ ?_)
  simp only [symbolSeminorm_one_zero, one_mul, bracketSeminorm_apply, ContinuousLinearMap.coe_snd']
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- **Powers of the bracket.** The function `⟨ξ⟩^m` is a symbol of order `m`. -/
theorem isSymbol_bracket_rpow (m : ℝ) : IsSymbol 1 0 m fun z : E × E ↦ bracket z.2 ^ m :=
  isSymbol_of_hasSymbolBounds_snd (hasSymbolBounds_bracket_rpow m)

/-- Continuous linear functions of `ξ` are symbols of order `1`. -/
theorem isSymbol_clm_snd (L : E →L[ℝ] F) : IsSymbol 1 0 1 fun z : E × E ↦ L z.2 := by
  refine isSymbol_of_hasSymbolBounds_snd (hasSymbolBounds_clm (fun _ ↦ L) (norm_nonneg L)
    (fun ξ ↦ bracket_rpow_nonneg ξ 1) (fun _ ξ ↦ ?_) fun _ ξ v ↦ ?_)
  · rw [Real.rpow_one]
    exact (L.le_opNorm ξ).trans (mul_le_mul_of_nonneg_left (norm_le_bracket ξ) (norm_nonneg L))
  · rw [Real.rpow_one, bracketSeminorm_apply, mul_assoc,
      mul_inv_cancel_left₀ (bracket_pos ξ).ne']
    exact L.le_opNorm v

/-- **Symbols of differential operators.** If `c` is smooth with bounded derivatives, then
`⟪v₁, ξ⟫ ⋯ ⟪v_k, ξ⟫ c(x)` is a symbol of order `k`. -/
theorem isSymbol_prod_inner_smul {c : E → F} (hc : ContDiff ℝ ∞ c)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ C) {k : ℕ} (v : Fin k → E) :
    IsSymbol 1 0 k fun z : E × E ↦ (∏ i, inner ℝ (v i) z.2) • c z.1 := by
  have h : IsSymbol 1 0 k fun z : E × E ↦ ∏ i, inner ℝ (v i) z.2 := by
    induction k with
    | zero => simpa using isSymbol_const (E := E) (1 : ℝ)
    | succ k ih =>
      have h1 := (ih fun i ↦ v i.castSucc).bilinear (ContinuousLinearMap.mul ℝ ℝ)
        (isSymbol_clm_snd (innerSL ℝ (v (Fin.last k))))
      simpa [Fin.prod_univ_castSucc] using h1
  simpa using h.bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    (isSymbol_of_bounded_iteratedFDeriv (ρ := 1) hc hb)

/-- **Schwartz functions of `ξ`** are symbols of every order. -/
theorem _root_.SchwartzMap.isSymbol_snd (f : 𝓢(E, F)) (m : ℝ) :
    IsSymbol 1 0 m fun z : E × E ↦ f z.2 := by
  refine isSymbol_of_hasSymbolBounds_snd ⟨fun _ ↦ f.smooth _, fun n ↦ ?_⟩
  let k := ⌈|m|⌉₊ + n
  obtain ⟨C, hC⟩ : ∃ C, ∀ ξ, (1 + ‖ξ‖) ^ k * ‖iteratedFDeriv ℝ n f ξ‖ ≤ C :=
    ⟨_, fun ξ ↦ SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl le_rfl f ξ⟩
  refine ⟨C, fun _ ξ v ↦ ((iteratedFDeriv ℝ n f ξ).le_opNorm v).trans ?_⟩
  have hξ := bracket_pos ξ
  have h1 : bracket ξ ^ (-m) * bracket ξ ^ n ≤ (1 + ‖ξ‖) ^ k := by
    calc bracket ξ ^ (-m) * bracket ξ ^ n ≤ bracket ξ ^ (⌈|m|⌉₊ : ℝ) * bracket ξ ^ n := by
          exact mul_le_mul_of_nonneg_right (bracket_rpow_mono ((neg_le_abs m).trans
            (Nat.le_ceil _))) (by positivity)
      _ = bracket ξ ^ k := by rw [Real.rpow_natCast, ← pow_add]
      _ ≤ (1 + ‖ξ‖) ^ k := by
          gcongr
          exact bracket_le_one_add ξ
  have h2 : ‖iteratedFDeriv ℝ n f ξ‖ ≤ C * bracket ξ ^ m * ((bracket ξ)⁻¹) ^ n := by
    have h3 : bracket ξ ^ (-m) * bracket ξ ^ n * ‖iteratedFDeriv ℝ n f ξ‖ ≤ C :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hC ξ)
    have h4 := bracket_rpow_pos ξ m
    rw [Real.rpow_neg hξ.le] at h3
    calc ‖iteratedFDeriv ℝ n f ξ‖ = ((bracket ξ ^ m)⁻¹ * bracket ξ ^ n
          * ‖iteratedFDeriv ℝ n f ξ‖) * bracket ξ ^ m * ((bracket ξ)⁻¹) ^ n := by
          rw [inv_pow]
          field_simp
      _ ≤ C * bracket ξ ^ m * ((bracket ξ)⁻¹) ^ n := by gcongr
  calc _ ≤ C * bracket ξ ^ m * ((bracket ξ)⁻¹) ^ n * ∏ i, ‖v i‖ := by gcongr
    _ = _ := by simp [bracketSeminorm_apply, Finset.prod_mul_distrib, mul_assoc]

end Bracket

/-! ### Scalar symbols -/

section Scalar

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {ρ δ m : ℝ}

/-- A scalar symbol times the identity. -/
def scalarSymbol (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (a : E × E → ℂ)
    (z : E × E) : F →L[ℂ] F :=
  a z • ContinuousLinearMap.id ℂ F

/-- A scalar symbol times the identity is a symbol of the same order. -/
theorem IsSymbol.scalarSymbol {a : E × E → ℂ} (ha : IsSymbol ρ δ m a) :
    IsSymbol ρ δ m (scalarSymbol F a) :=
  ha.clm_comp ((ContinuousLinearMap.lsmul ℝ ℂ (E := F →L[ℂ] F)).flip (ContinuousLinearMap.id ℂ F))

end Scalar

end PDEResLib

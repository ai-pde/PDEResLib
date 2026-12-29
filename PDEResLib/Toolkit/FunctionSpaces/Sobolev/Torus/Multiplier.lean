import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Fourier multipliers on `Hˢ(𝕋ᵈ)`

A symbol `m : ℤᵈ → ℂ` with `|m(k)| ⟨k⟩ᵗ ≤ C ⟨k⟩ˢ` for all `k` (`TorusSobolev.IsMultiplier m s t C`)
defines a bounded operator `mult m : Hˢ → Hᵗ`, `(mult m u)^(k) = m(k) û(k)`, of norm `≤ C`.
Multipliers compose by multiplying symbols, so they all commute with each other. These operators
are the only way to pass between the spaces `Hˢ(𝕋ᵈ) = PDEResLib.TorusSobolev d s` for different `s`.

## Main definitions

* `TorusSobolev.mult m hm : Hˢ →L Hᵗ`: the multiplier with symbol `m`;
* `TorusSobolev.inclusion h : Hˢ →L Hᵗ`: the inclusion `Hˢ ⊂ Hᵗ` for `t ≤ s` (symbol `1`);
* `TorusSobolev.bessel r : Hˢ →L H^{s−r}`: the Bessel potential `Λʳ = (1 − Δ/4π²)^{r/2}`
  (symbol `⟨k⟩ʳ`), and `TorusSobolev.besselₗᵢ r`, the same map as a linear isometric equivalence;
* `TorusSobolev.partialDeriv j : Hˢ →L H^{s−1}`: the derivative `∂ⱼ` (symbol `2πi kⱼ`);
* `TorusSobolev.laplacian : Hˢ →L H^{s−2}`: the Laplacian `Δ` (symbol `−4π²|k|²`);
* `TorusSobolev.proj N : Hˢ →L Hˢ`: the Fourier truncation `P_N` to `|k| ≤ N`
  (symbol `projSymbol N k = 1_{|k|² ≤ N²}`), and `TorusSobolev.projSmooth N h : Hˢ →L Hᵗ` for
  `s ≤ t`.

## Main statements

* `coeff_mult`, `norm_mult_le`, `mult_mult` (composition), `inner_mult_left` (adjoint);
* `norm_bessel`, `inclusion_injective`, `inclusion_inclusion`;
* `coeff_laplacian_eq_sum`: `Δ = Σⱼ ∂ⱼ∂ⱼ`;
* `proj_proj`, `inner_proj_left` (self-adjoint), `norm_proj_le`, `tendsto_proj` (`P_N u → u`),
  `norm_projSmooth_le` (`‖P_N u‖_{Hᵗ} ≤ (1 + N²)^{(t−s)/2} ‖u‖_{Hˢ}` for `t ≥ s`).

## Implementation notes

`mult m hm` is the diagonal operator `a ↦ (⟨k⟩ᵗ ⟨k⟩^{-s} m(k) aₖ)ₖ` on `ℓ²(ℤᵈ)`, conjugated by the
isometries `weightedSeqₗᵢ`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace PDEResLib

namespace TorusSobolev

/-! ### Diagonal operators on `ℓ²` -/

section Diag

variable {ι : Type*}

/-- A uniformly bounded family of coordinate operators sends square-summable vectors to
square-summable vectors by diagonal action. -/
private theorem memℓp_diag (w : ι → ℂ) (C : ℝ) (hw : ∀ i, ‖w i‖ ≤ C)
    (a : lp (fun _ : ι ↦ ℂ) 2) : Memℓp (fun i ↦ w i * a i) 2 := by
  refine Memℓp.mono (g := fun i ↦ C * ‖a i‖) ((lp.memℓp a).norm.const_smul C) fun i ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)

/-- If `0 ≤ C` and `∀ i, ‖w i‖ ≤ C`, then the norm of `(⟨fun i ↦ w i * a i, memℓp_diag w C hw a⟩
: lp (fun _ : ι ↦ ℂ) 2)` is bounded above by `C * ‖a‖`. -/
private theorem norm_diag_le (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C)
    (a : lp (fun _ : ι ↦ ℂ) 2) :
    ‖(⟨fun i ↦ w i * a i, memℓp_diag w C hw a⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ≤ C * ‖a‖ := by
  have h : ‖(C : ℂ) • a‖ = C * ‖a‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
  rw [← h]
  refine lp.norm_mono two_ne_zero fun i ↦ ?_
  change ‖w i * a i‖ ≤ _
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)

/-- The diagonal operator `a ↦ (wᵢ aᵢ)` on `ℓ²(ι)`, for a weight bounded by `C`. -/
private def diagLp (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨fun i ↦ w i * a i, memℓp_diag w C hw a⟩
      map_add' := by
        intro a b
        ext i
        simp only [FunLike.coe_add, Pi.add_apply]
        exact mul_add _ _ _
      map_smul' := by
        intro c a
        ext i
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact mul_left_comm _ _ _ }
    C fun a ↦ norm_diag_le w C hC hw a

/-- If `0 ≤ C` and `∀ i, ‖w i‖ ≤ C`, then `diagLp w C hC hw a i` equals `w i * a i`. -/
@[simp] private theorem diagLp_apply (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C)
    (a : lp (fun _ : ι ↦ ℂ) 2) (i : ι) : diagLp w C hC hw a i = w i * a i := rfl

/-- If `0 ≤ C` and `∀ i, ‖w i‖ ≤ C`, then the norm of `diagLp w C hC hw a` is bounded above by `C
* ‖a‖`. -/
private theorem norm_diagLp_apply_le (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C)
    (a : lp (fun _ : ι ↦ ℂ) 2) : ‖diagLp w C hC hw a‖ ≤ C * ‖a‖ :=
  (diagLp w C hC hw).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ hC _) a

end Diag

variable {d : Type*} [Fintype d]

/-! ### Multipliers -/

/-- `m` is a multiplier `Hˢ → Hᵗ` with bound `C`: `|m(k)| ⟨k⟩ᵗ ≤ C ⟨k⟩ˢ` for all `k`. -/
structure IsMultiplier (m : (d → ℤ) → ℂ) (s t C : ℝ) : Prop where
  /-- The bound is nonnegative. -/
  nonneg : 0 ≤ C
  /-- The multiplier satisfies `|m(k)| ⟨k⟩ᵗ ≤ C ⟨k⟩ˢ`. -/
  bound : ∀ k, ‖m k‖ * bracket k ^ t ≤ C * bracket k ^ s

namespace IsMultiplier

/-- A multiplier bound can be weakened to a larger constant. -/
theorem mono_const {m : (d → ℤ) → ℂ} {s t C C' : ℝ} (h : IsMultiplier m s t C) (hC : C ≤ C') :
    IsMultiplier m s t C' :=
  ⟨h.nonneg.trans hC, fun k ↦
    (h.bound k).trans (mul_le_mul_of_nonneg_right hC (rpow_bracket_pos k s).le)⟩

/-- Composition: `Hˢ → Hᵗ → Hʳ`. -/
theorem mul {m₁ m₂ : (d → ℤ) → ℂ} {s t r C₁ C₂ : ℝ} (h₁ : IsMultiplier m₁ t r C₁)
    (h₂ : IsMultiplier m₂ s t C₂) : IsMultiplier (fun k ↦ m₁ k * m₂ k) s r (C₁ * C₂) := by
  refine ⟨mul_nonneg h₁.nonneg h₂.nonneg, fun k ↦ ?_⟩
  calc ‖m₁ k * m₂ k‖ * bracket k ^ r = ‖m₂ k‖ * (‖m₁ k‖ * bracket k ^ r) := by
        rw [norm_mul]; ring
    _ ≤ ‖m₂ k‖ * (C₁ * bracket k ^ t) := mul_le_mul_of_nonneg_left (h₁.bound k) (norm_nonneg _)
    _ = C₁ * (‖m₂ k‖ * bracket k ^ t) := by ring
    _ ≤ C₁ * (C₂ * bracket k ^ s) := mul_le_mul_of_nonneg_left (h₂.bound k) h₁.nonneg
    _ = C₁ * C₂ * bracket k ^ s := by ring

/-- The adjoint symbol `conj m` (same bound, on `Hˢ → Hˢ`). -/
theorem star {m : (d → ℤ) → ℂ} {s C : ℝ} (h : IsMultiplier m s s C) :
    IsMultiplier (fun k ↦ conj (m k)) s s C :=
  ⟨h.nonneg, fun k ↦ by simpa only [RCLike.norm_conj] using h.bound k⟩

/-- A symbol bounded by `C` is a multiplier `Hˢ → Hˢ`. -/
theorem of_bounded {m : (d → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C) (hm : ∀ k, ‖m k‖ ≤ C) (s : ℝ) :
    IsMultiplier m s s C :=
  ⟨hC, fun k ↦ mul_le_mul_of_nonneg_right (hm k) (rpow_bracket_pos k s).le⟩

end IsMultiplier

variable {s t r C : ℝ}

/-- If `IsMultiplier m s t C`, then the norm of `((bracket k ^ t * bracket k ^ (-s) : ℝ) : ℂ) * m
k` is bounded above by `C`. -/
private theorem norm_weight_le {s t C : ℝ} (m : (d → ℤ) → ℂ) (hm : IsMultiplier m s t C)
    (k : d → ℤ) : ‖((bracket k ^ t * bracket k ^ (-s) : ℝ) : ℂ) * m k‖ ≤ C := by
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos (rpow_bracket_pos k t) (rpow_bracket_pos k (-s))).le]
  calc bracket k ^ t * bracket k ^ (-s) * ‖m k‖
      = (‖m k‖ * bracket k ^ t) * bracket k ^ (-s) := by ring
    _ ≤ (C * bracket k ^ s) * bracket k ^ (-s) :=
      mul_le_mul_of_nonneg_right (hm.bound k) (rpow_bracket_pos k (-s)).le
    _ = C := by rw [mul_assoc, rpow_bracket_mul_rpow_neg, mul_one]

/-- The Fourier multiplier `Hˢ → Hᵗ` with symbol `m`: `(mult m u)^(k) = m(k) û(k)`. -/
def mult (m : (d → ℤ) → ℂ) (hm : IsMultiplier m s t C) : TorusSobolev d s →L[ℂ] TorusSobolev d t :=
  (weightedSeqₗᵢ d t).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp <|
    (diagLp (fun k ↦ ((bracket k ^ t * bracket k ^ (-s) : ℝ) : ℂ) * m k) C hm.nonneg
      (norm_weight_le m hm)).comp
    (weightedSeqₗᵢ d s).toContinuousLinearEquiv.toContinuousLinearMap

/-- **Fourier multipliers**: `(mult m u)^(k) = m(k) û(k)`. -/
@[simp] theorem coeff_mult (m : (d → ℤ) → ℂ) (hm : IsMultiplier m s t C) (u : TorusSobolev d s)
    (k : d → ℤ) :
    coeff (mult m hm u) k = m k * coeff u k := by
  have h : ((bracket k ^ (-t) : ℝ) : ℂ) * ((bracket k ^ t : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_comm, rpow_bracket_mul_rpow_neg, Complex.ofReal_one]
  simp only [coeff, mult]
  simp
  linear_combination (((bracket k ^ (-s) : ℝ) : ℂ) * m k * u.weightedSeq k) * h

/-- `‖mult m u‖_{Hᵗ} ≤ C ‖u‖_{Hˢ}`. -/
theorem norm_mult_le (m : (d → ℤ) → ℂ) (hm : IsMultiplier m s t C) (u : TorusSobolev d s) :
    ‖mult m hm u‖ ≤ C * ‖u‖ := by
  simpa [mult, norm_def] using
    norm_diagLp_apply_le _ C hm.nonneg (norm_weight_le m hm) u.weightedSeq

/-- Multipliers compose by multiplying symbols. -/
theorem mult_mult {m₁ m₂ m : (d → ℤ) → ℂ} {C₁ C₂ C₃ : ℝ} (h₁ : IsMultiplier m₁ t r C₁)
    (h₂ : IsMultiplier m₂ s t C₂) (h : IsMultiplier m s r C₃) (hm : ∀ k, m k = m₁ k * m₂ k)
    (u : TorusSobolev d s) : mult m₁ h₁ (mult m₂ h₂ u) = mult m h u :=
  ext fun k ↦ by simp [hm, mul_assoc]

/-- The adjoint of a multiplier `Hˢ → Hˢ` is the multiplier with the conjugate symbol. -/
theorem inner_mult_left (m : (d → ℤ) → ℂ) (hm : IsMultiplier m s s C) (u v : TorusSobolev d s) :
    ⟪mult m hm u, v⟫_ℂ = ⟪u, mult (fun k ↦ conj (m k)) hm.star v⟫_ℂ := by
  rw [inner_eq, inner_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [coeff_mult, map_mul]
  ring

/-! ### Inclusions `Hˢ ⊂ Hᵗ` -/

/-- The symbol `1` maps `Hˢ` to `Hᵗ` for `t ≤ s`, with bound `1`. -/
theorem isMultiplier_one (h : t ≤ s) : IsMultiplier (d := d) (fun _ ↦ 1) s t 1 :=
  ⟨zero_le_one, fun k ↦ by simpa only [norm_one, one_mul] using rpow_bracket_le_rpow k h⟩

/-- The inclusion `Hˢ ⊂ Hᵗ`, `t ≤ s`. -/
def inclusion (h : t ≤ s) : TorusSobolev d s →L[ℂ] TorusSobolev d t := mult _ (isMultiplier_one h)

/-- The inclusion keeps the Fourier coefficients. -/
@[simp] theorem coeff_inclusion (h : t ≤ s) (u : TorusSobolev d s) (k : d → ℤ) :
    coeff (inclusion h u) k = coeff u k := by
  simp [inclusion]

/-- `‖u‖_{Hᵗ} ≤ ‖u‖_{Hˢ}` for `t ≤ s`. -/
theorem norm_inclusion_le (h : t ≤ s) (u : TorusSobolev d s) : ‖inclusion h u‖ ≤ ‖u‖ :=
  (norm_mult_le _ _ u).trans_eq (one_mul _)

/-- The inclusion `Hˢ ⊂ Hᵗ` is injective. -/
theorem inclusion_injective (h : t ≤ s) : Function.Injective (inclusion (d := d) h) := by
  intro u v huv
  ext k
  simpa using congrArg (fun w ↦ coeff w k) huv

/-- Inclusions compose. -/
@[simp] theorem inclusion_inclusion (h₁ : t ≤ s) (h₂ : r ≤ t) (u : TorusSobolev d s) :
    inclusion h₂ (inclusion h₁ u) = inclusion (h₂.trans h₁) u :=
  ext fun k ↦ by simp

/-! ### Bessel potentials `Λʳ` -/

/-- The symbol `⟨k⟩ʳ` maps `Hˢ` to `H^{s−r}`, with bound `1`. -/
theorem isMultiplier_bessel (r : ℝ) :
    IsMultiplier (d := d) (fun k ↦ ((bracket k ^ r : ℝ) : ℂ)) s (s - r) 1 := by
  refine ⟨zero_le_one, fun k ↦ le_of_eq ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (rpow_bracket_pos k r).le, one_mul,
    ← Real.rpow_add (bracket_pos k)]
  ring_nf

/-- `Λʳ : Hˢ → H^{s−r}`, symbol `⟨k⟩ʳ`. -/
def bessel (r : ℝ) : TorusSobolev d s →L[ℂ] TorusSobolev d (s - r) := mult _ (isMultiplier_bessel r)

/-- `(Λʳ u)^(k) = ⟨k⟩ʳ û(k)`. -/
@[simp] theorem coeff_bessel (r : ℝ) (u : TorusSobolev d s) (k : d → ℤ) :
    coeff (bessel r u) k = ((bracket k ^ r : ℝ) : ℂ) * coeff u k :=
  coeff_mult _ _ u k

/-- `Λʳ` is an isometry `Hˢ → H^{s−r}`. -/
theorem norm_bessel (r : ℝ) (u : TorusSobolev d s) : ‖bessel r u‖ = ‖u‖ := by
  have h : ‖bessel r u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    refine tsum_congr fun k ↦ ?_
    rw [coeff_bessel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_bracket_pos k r).le,
      mul_pow, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos k).le,
      ← Real.rpow_add (bracket_pos k)]
    congr 2
    push_cast
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The symbol `⟨k⟩^{-r}` maps `H^{s−r}` to `Hˢ` (the inverse of `Λʳ`). -/
theorem isMultiplier_bessel_neg (r : ℝ) :
    IsMultiplier (d := d) (fun k ↦ ((bracket k ^ (-r) : ℝ) : ℂ)) (s - r) s 1 := by
  simpa using isMultiplier_bessel (d := d) (s := s - r) (-r)

/-- `((bracket k ^ (-r) : ℝ) : ℂ) * (((bracket k ^ r : ℝ) : ℂ) * c)` equals `c`. -/
private theorem bessel_neg_mul (r : ℝ) (k : d → ℤ) (c : ℂ) :
    ((bracket k ^ (-r) : ℝ) : ℂ) * (((bracket k ^ r : ℝ) : ℂ) * c) = c := by
  rw [← mul_assoc, ← Complex.ofReal_mul, rpow_bracket_neg_mul_rpow, Complex.ofReal_one, one_mul]

/-- `Λʳ : Hˢ ≃ₗᵢ H^{s−r}` as a linear isometric equivalence; its inverse has symbol `⟨k⟩^{-r}`
(`coeff_besselₗᵢ_symm`). -/
def besselₗᵢ (r : ℝ) : TorusSobolev d s ≃ₗᵢ[ℂ] TorusSobolev d (s - r) where
  toFun := bessel r
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := mult _ (isMultiplier_bessel_neg r)
  left_inv u := ext fun k ↦ by simp only [coeff_mult, coeff_bessel, bessel_neg_mul]
  right_inv v := ext fun k ↦ by
    simp only [coeff_mult, coeff_bessel]
    rw [← mul_assoc, ← Complex.ofReal_mul, rpow_bracket_mul_rpow_neg, Complex.ofReal_one, one_mul]
  norm_map' := norm_bessel r

/-- `besselₗᵢ r` is `Λʳ`. -/
@[simp] theorem besselₗᵢ_apply (r : ℝ) (u : TorusSobolev d s) : besselₗᵢ r u = bessel r u := rfl

/-- The inverse of `Λʳ` has symbol `⟨k⟩^{-r}`. -/
@[simp] theorem coeff_besselₗᵢ_symm (r : ℝ) (v : TorusSobolev d (s - r)) (k : d → ℤ) :
    coeff ((besselₗᵢ r).symm v) k = ((bracket k ^ (-r) : ℝ) : ℂ) * coeff v k :=
  coeff_mult _ (isMultiplier_bessel_neg r) v k

/-! ### Derivatives and the Laplacian -/

/-- The symbol `2πi kⱼ` maps `Hˢ` to `H^{s−1}`, with bound `2π`. -/
theorem isMultiplier_partialDeriv (j : d) :
    IsMultiplier (d := d) (fun k ↦ 2 * Real.pi * Complex.I * (k j : ℂ)) s (s - 1)
      (2 * Real.pi) := by
  refine ⟨by positivity, fun k ↦ ?_⟩
  have hn : ‖2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)‖ = 2 * Real.pi * |(k j : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one, ← Complex.ofReal_intCast, Complex.norm_real,
      Real.norm_eq_abs]
    norm_num
  rw [hn]
  conv_rhs => rw [show s = 1 + (s - 1) by ring, Real.rpow_add (bracket_pos k), Real.rpow_one]
  have h1 := abs_le_bracket k j
  have h2 := (rpow_bracket_pos k (s - 1)).le
  have h3 : 0 ≤ 2 * Real.pi := by positivity
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) h3

/-- `∂ⱼ : Hˢ → H^{s−1}`, symbol `2πi kⱼ`. -/
def partialDeriv (j : d) : TorusSobolev d s →L[ℂ] TorusSobolev d (s - 1) :=
  mult _ (isMultiplier_partialDeriv j)

/-- `(∂ⱼ u)^(k) = 2πi kⱼ û(k)`. -/
@[simp] theorem coeff_partialDeriv (j : d) (u : TorusSobolev d s) (k : d → ℤ) :
    coeff (partialDeriv j u) k = 2 * Real.pi * Complex.I * (k j : ℂ) * coeff u k :=
  coeff_mult _ _ u k

/-- `‖∂ⱼ u‖_{H^{s−1}} ≤ 2π ‖u‖_{Hˢ}`. -/
theorem norm_partialDeriv_le (j : d) (u : TorusSobolev d s) :
    ‖partialDeriv j u‖ ≤ 2 * Real.pi * ‖u‖ :=
  norm_mult_le _ _ u

/-- The symbol `−4π²|k|²` maps `Hˢ` to `H^{s−2}`, with bound `4π²`. -/
theorem isMultiplier_laplacian :
    IsMultiplier (d := d) (fun k ↦ -(4 * Real.pi ^ 2 * normSq k : ℝ)) s (s - 2)
      (4 * Real.pi ^ 2) := by
  refine ⟨by positivity, fun k ↦ ?_⟩
  have hn : ‖-((4 * Real.pi ^ 2 * normSq k : ℝ) : ℂ)‖ = 4 * Real.pi ^ 2 * normSq k := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by have := normSq_nonneg k; positivity)]
  rw [hn]
  conv_rhs => rw [show s = 2 + (s - 2) by ring, Real.rpow_add (bracket_pos k)]
  have h1 : normSq k ≤ bracket k ^ (2 : ℝ) := by
    rw [Real.rpow_two, bracket_sq]; linarith
  have h2 := (rpow_bracket_pos k (s - 2)).le
  have h3 : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) h3

/-- `Δ : Hˢ → H^{s−2}`, symbol `−4π²|k|²`. -/
def laplacian : TorusSobolev d s →L[ℂ] TorusSobolev d (s - 2) := mult _ isMultiplier_laplacian

/-- `(Δu)^(k) = −4π²|k|² û(k)`. -/
@[simp] theorem coeff_laplacian (u : TorusSobolev d s) (k : d → ℤ) :
    coeff (laplacian u) k = -(4 * Real.pi ^ 2 * normSq k : ℝ) * coeff u k :=
  coeff_mult _ _ u k

/-- `Δ = Σⱼ ∂ⱼ∂ⱼ`, on coefficients. -/
theorem coeff_laplacian_eq_sum (u : TorusSobolev d s) (k : d → ℤ) :
    coeff (laplacian u) k = ∑ j, coeff (partialDeriv j (partialDeriv j u)) k := by
  simp only [coeff_laplacian, coeff_partialDeriv, normSq]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination (-(4 * (Real.pi : ℂ) ^ 2 * (k j : ℂ) ^ 2 * coeff u k)) * Complex.I_sq

/-! ### Fourier truncation `P_N` -/

/-- The symbol of `P_N`: the indicator of `|k|² ≤ N²`. -/
def projSymbol (N : ℕ) (k : d → ℤ) : ℂ := if normSq k ≤ (N : ℝ) ^ 2 then 1 else 0

/-- The symbol of `P_N` maps `Hˢ` to itself, with bound `1`. -/
theorem isMultiplier_proj (N : ℕ) : IsMultiplier (d := d) (projSymbol N) s s 1 :=
  IsMultiplier.of_bounded zero_le_one (fun k ↦ by unfold projSymbol; split_ifs <;> simp) s

/-- The Fourier truncation `P_N : Hˢ → Hˢ` to the modes `|k| ≤ N`. -/
def proj (N : ℕ) : TorusSobolev d s →L[ℂ] TorusSobolev d s := mult _ (isMultiplier_proj N)

/-- `(P_N u)^(k) = 1_{|k|² ≤ N²} û(k)`. -/
@[simp] theorem coeff_proj (N : ℕ) (u : TorusSobolev d s) (k : d → ℤ) :
    coeff (proj N u) k = projSymbol N k * coeff u k :=
  coeff_mult _ _ u k

/-- `P_N` is a projection: `P_N P_N = P_N`. -/
theorem proj_proj (N : ℕ) (u : TorusSobolev d s) : proj N (proj N u) = proj N u := by
  ext k
  simp only [coeff_proj]
  unfold projSymbol
  split_ifs <;> simp

/-- `P_N` is self-adjoint. -/
theorem inner_proj_left (N : ℕ) (u v : TorusSobolev d s) : ⟪proj N u, v⟫_ℂ = ⟪u, proj N v⟫_ℂ := by
  rw [inner_eq, inner_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [coeff_proj]
  unfold projSymbol
  split_ifs <;> simp

/-- `‖P_N u‖_{Hˢ} ≤ ‖u‖_{Hˢ}`. -/
theorem norm_proj_le (N : ℕ) (u : TorusSobolev d s) : ‖proj N u‖ ≤ ‖u‖ :=
  (norm_mult_le _ _ u).trans_eq (one_mul _)

/-- `P_N u → u` in `Hˢ`. -/
theorem tendsto_proj (u : TorusSobolev d s) : Tendsto (fun N ↦ proj N u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key : ∀ N : ℕ, ‖proj N u - u‖ ^ 2 =
      ∑' k, bracket k ^ (2 * s) * ‖(projSymbol N k - 1) * coeff u k‖ ^ 2 := fun N ↦ by
    rw [norm_sq_eq]
    refine tsum_congr fun k ↦ ?_
    rw [coeff_sub, coeff_proj, sub_mul, one_mul]
  have hsq : Tendsto (fun N : ℕ ↦ ‖proj N u - u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [key]
    have h := tendsto_tsum_of_dominated_convergence
      (f := fun (N : ℕ) k ↦ bracket k ^ (2 * s) * ‖(projSymbol N k - 1) * coeff u k‖ ^ 2)
      (g := fun _ ↦ (0 : ℝ)) (𝓕 := atTop) (summable_norm_sq u) ?_ ?_
    · simpa using h
    · intro k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈normSq k⌉₊] with N hN
      have hk : normSq k ≤ (N : ℝ) ^ 2 :=
        calc normSq k ≤ (⌈normSq k⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (N : ℝ) := by exact_mod_cast hN
          _ ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero N
      simp [projSymbol, hk]
    · refine Eventually.of_forall fun N k ↦ ?_
      have hb := (rpow_bracket_pos k (2 * s)).le
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ hb
      gcongr
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      unfold projSymbol
      split_ifs <;> simp
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h
  exact h.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)

/-- `P_N` commutes with every multiplier `Hˢ → Hᵗ`. -/
theorem proj_mult_comm (m : (d → ℤ) → ℂ) (hm : IsMultiplier m s t C) (N : ℕ)
    (u : TorusSobolev d s) :
    proj N (mult m hm u) = mult m hm (proj N u) :=
  ext fun k ↦ by simp only [coeff_proj, coeff_mult]; ring

/-- The symbol of `P_N` maps `Hˢ` to `Hᵗ` (`s ≤ t`), with bound `(1 + N²)^{(t−s)/2}`. -/
theorem isMultiplier_projSmooth (N : ℕ) (h : s ≤ t) :
    IsMultiplier (d := d) (projSymbol N) s t ((1 + (N : ℝ) ^ 2) ^ ((t - s) / 2)) := by
  refine ⟨by positivity, fun k ↦ ?_⟩
  unfold projSymbol
  split_ifs with hk
  · have e1 : bracket k ^ t = bracket k ^ (t - s) * bracket k ^ s := by
      rw [← Real.rpow_add (bracket_pos k)]; ring_nf
    have e2 : bracket k ^ (t - s) = (1 + normSq k) ^ ((t - s) / 2) := by
      rw [← bracket_sq, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos k).le]
      congr 1
      push_cast
      ring
    rw [norm_one, one_mul, e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_bracket_pos k s).le
    exact Real.rpow_le_rpow (by linarith [normSq_nonneg k]) (by linarith) (by linarith)
  · rw [norm_zero, zero_mul]
    exact mul_nonneg (by positivity) (rpow_bracket_pos k s).le

/-- `P_N` as a smoothing map `Hˢ → Hᵗ` (`t ≥ s`), with `‖P_N u‖_{Hᵗ} ≤ ⟨N⟩^{t−s} ‖u‖_{Hˢ}`. -/
def projSmooth (N : ℕ) (h : s ≤ t) : TorusSobolev d s →L[ℂ] TorusSobolev d t :=
  mult _ (isMultiplier_projSmooth N h)

/-- `(P_N u)^(k) = 1_{|k|² ≤ N²} û(k)`, for `P_N : Hˢ → Hᵗ`. -/
@[simp] theorem coeff_projSmooth (N : ℕ) (h : s ≤ t) (u : TorusSobolev d s) (k : d → ℤ) :
    coeff (projSmooth N h u) k = projSymbol N k * coeff u k :=
  coeff_mult _ _ u k

/-- **Bernstein-type bound**: `‖P_N u‖_{Hᵗ} ≤ (1 + N²)^{(t−s)/2} ‖u‖_{Hˢ}` for `s ≤ t`. -/
theorem norm_projSmooth_le (N : ℕ) (h : s ≤ t) (u : TorusSobolev d s) :
    ‖projSmooth N h u‖ ≤ (1 + (N : ℝ) ^ 2) ^ ((t - s) / 2) * ‖u‖ :=
  norm_mult_le _ _ u

end TorusSobolev

end PDEResLib

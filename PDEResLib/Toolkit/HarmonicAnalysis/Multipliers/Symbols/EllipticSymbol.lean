import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Constant-coefficient symbols and ellipticity

For a constant-coefficient operator `P(∂) = Σ_{|α| ≤ m} c_α ∂^α` on `ℝᵈ` we define its (full)
symbol `P(ξ) = Σ_{|α| ≤ m} c_α ξ^α`, its principal symbol `P_m(ξ) = Σ_{|α| = m} c_α ξ^α` and the
lower-order part `P_{<m}`. Multi-indices are functions `α : Fin d → ℕ` of degree `|α| = Σ α i`;
the coefficients may live in any `RCLike` field (real for `P`, complex for the Fourier symbol
`P(iξ)`).

`P(∂)` is *elliptic of order `m`* if `P_m(ξ) ≠ 0` for every `ξ ≠ 0`. The main results:

* `EllipticSymbol.principal_smul`: homogeneity `P_m(rξ) = r^m P_m(ξ)`;
* `EllipticSymbol.norm_lower_le`: `|P_{<m}(ξ)| ≤ (Σ_{|α|<m} |c_α|) |ξ|^{m-1}` for `|ξ| ≥ 1`;
* `EllipticSymbol.IsElliptic.exists_lower_bound`: ellipticity gives `C, R > 0` with
  `|P(ξ)| ≥ C |ξ|^m` for `|ξ| ≥ R` (and one may take `R ≥ 1`);
  `EllipticSymbol.IsElliptic.exists_lower_bound_smul`: the same for the rescaled symbol `P(aξ)`;
* `EllipticSymbol.isElliptic_of_lower_bound`: the converse;
* `EllipticSymbol.isElliptic_iff`: the characterisation of ellipticity;
* `EllipticSymbol.isElliptic_fourierCoeff`: the complex Fourier symbol `P(iξ)` of an elliptic
  real operator is again elliptic.
-/

open Finset

namespace EllipticSymbol

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The degree `|α| = Σ α i` of a multi-index. -/
def degree (α : Fin d → ℕ) : ℕ := ∑ i, α i

/-- The finite set of multi-indices of degree `≤ m`. -/
def indicesLE (d m : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ range (m + 1)).filter fun α ↦ degree α ≤ m

/-- The finite set of multi-indices of degree exactly `m`. -/
def indicesEq (d m : ℕ) : Finset (Fin d → ℕ) :=
  (indicesLE d m).filter fun α ↦ degree α = m

/-- The finite set of multi-indices of degree `< m`. -/
def indicesLT (d m : ℕ) : Finset (Fin d → ℕ) :=
  (indicesLE d m).filter fun α ↦ ¬ degree α = m

/-- `α` belongs to `indicesLE d m` if and only if `degree α` is bounded above by `m`. -/
theorem mem_indicesLE {m : ℕ} {α : Fin d → ℕ} : α ∈ indicesLE d m ↔ degree α ≤ m := by
  unfold indicesLE
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun i ↦ ?_, h⟩
    rw [mem_range, Nat.lt_succ_iff]
    exact le_trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (mem_univ i)) h

/-- `α` belongs to `indicesEq d m` if and only if `degree α` equals `m`. -/
theorem mem_indicesEq {m : ℕ} {α : Fin d → ℕ} : α ∈ indicesEq d m ↔ degree α = m := by
  unfold indicesEq
  rw [mem_filter, mem_indicesLE]
  constructor
  · exact fun h ↦ h.2
  · exact fun h ↦ ⟨h.le, h⟩

/-- `α` belongs to `indicesLT d m` if and only if `degree α` is strictly less than `m`. -/
theorem mem_indicesLT {m : ℕ} {α : Fin d → ℕ} : α ∈ indicesLT d m ↔ degree α < m := by
  unfold indicesLT
  rw [mem_filter, mem_indicesLE]
  constructor
  · exact fun h ↦ lt_of_le_of_ne h.1 h.2
  · exact fun h ↦ ⟨h.le, h.ne⟩

/-- The monomial `ξ^α = ∏ ξᵢ^{αᵢ}`. -/
def monomial (α : Fin d → ℕ) (ξ : E) : ℝ := ∏ i, ξ i ^ α i

/-- `monomial α (r • ξ)` equals `r ^ degree α * monomial α ξ`. -/
theorem monomial_smul (α : Fin d → ℕ) (r : ℝ) (ξ : E) :
    monomial α (r • ξ) = r ^ degree α * monomial α ξ := by
  unfold monomial degree
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum]

/-- The absolute value of `monomial α ξ` is bounded above by `‖ξ‖ ^ degree α`. -/
theorem abs_monomial_le (α : Fin d → ℕ) (ξ : E) : |monomial α ξ| ≤ ‖ξ‖ ^ degree α := by
  unfold monomial degree
  rw [abs_prod, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have := PiLp.norm_apply_le ξ i
  rwa [Real.norm_eq_abs] at this

/-- `monomial α` is continuous. -/
theorem continuous_monomial (α : Fin d → ℕ) : Continuous (monomial α) := by
  unfold monomial
  exact continuous_finsetProd _ fun i _ ↦ (by fun_prop : Continuous fun ξ : E ↦ ξ i).pow _

section symbol

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The full symbol `P(ξ) = Σ_{|α| ≤ m} c_α ξ^α`. -/
def symbol (c : (Fin d → ℕ) → 𝕜) (m : ℕ) (ξ : E) : 𝕜 :=
  ∑ α ∈ indicesLE d m, c α * (monomial α ξ : 𝕜)

/-- The principal symbol `P_m(ξ) = Σ_{|α| = m} c_α ξ^α`. -/
def principal (c : (Fin d → ℕ) → 𝕜) (m : ℕ) (ξ : E) : 𝕜 :=
  ∑ α ∈ indicesEq d m, c α * (monomial α ξ : 𝕜)

/-- The lower-order part `P_{<m}(ξ) = Σ_{|α| < m} c_α ξ^α`. -/
def lower (c : (Fin d → ℕ) → 𝕜) (m : ℕ) (ξ : E) : 𝕜 :=
  ∑ α ∈ indicesLT d m, c α * (monomial α ξ : 𝕜)

/-- `P(∂)` is elliptic of order `m`: `P_m(ξ) ≠ 0` for every `ξ ≠ 0`. -/
def IsElliptic (c : (Fin d → ℕ) → 𝕜) (m : ℕ) : Prop :=
  ∀ ξ : E, ξ ≠ 0 → principal c m ξ ≠ 0

/-- `symbol c m ξ` equals `principal c m ξ + lower c m ξ`. -/
theorem symbol_eq_principal_add_lower (c : (Fin d → ℕ) → 𝕜) (m : ℕ) (ξ : E) :
    symbol c m ξ = principal c m ξ + lower c m ξ := by
  unfold symbol principal lower indicesEq indicesLT
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- Homogeneity of the principal symbol: `P_m(rξ) = r^m P_m(ξ)`. -/
theorem principal_smul (c : (Fin d → ℕ) → 𝕜) (m : ℕ) (r : ℝ) (ξ : E) :
    principal c m (r • ξ) = (r : 𝕜) ^ m * principal c m ξ := by
  unfold principal
  rw [mul_sum]
  refine sum_congr rfl fun α hα ↦ ?_
  rw [mem_indicesEq] at hα
  rw [monomial_smul, hα]
  push_cast
  ring

/-- `principal c m` is continuous. -/
theorem continuous_principal (c : (Fin d → ℕ) → 𝕜) (m : ℕ) : Continuous (principal c m) := by
  unfold principal
  exact continuous_finsetSum _ fun α _ ↦
    continuous_const.mul (RCLike.continuous_ofReal.comp (continuous_monomial α))

/-- The lower-order part is bounded by `C₁ |ξ|^{m-1}` for `|ξ| ≥ 1`, `C₁ = Σ_{|α|<m} |c_α|`. -/
theorem norm_lower_le (c : (Fin d → ℕ) → 𝕜) (m : ℕ) {ξ : E} (hξ : 1 ≤ ‖ξ‖) :
    ‖lower c m ξ‖ ≤ (∑ α ∈ indicesLT d m, ‖c α‖) * ‖ξ‖ ^ (m - 1) := by
  unfold lower
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun α hα ↦ ?_
  rw [mem_indicesLT] at hα
  rw [norm_mul, RCLike.norm_ofReal]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (abs_monomial_le α ξ).trans ?_
  exact pow_le_pow_right₀ hξ (Nat.le_sub_one_of_lt hα)

/-- The lower-order part is `o(|ξ|^m)` at infinity. -/
theorem exists_norm_lower_le_mul (c : (Fin d → ℕ) → 𝕜) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ξ : E, R ≤ ‖ξ‖ → ‖lower c m ξ‖ ≤ ε * ‖ξ‖ ^ m := by
  obtain _ | n := m
  · refine ⟨1, le_rfl, fun ξ _ ↦ ?_⟩
    rw [lower, sum_eq_zero fun α hα ↦ absurd (mem_indicesLT.mp hα) (Nat.not_lt_zero _), norm_zero]
    positivity
  set A := ∑ α ∈ indicesLT d (n + 1), ‖c α‖ with hA
  refine ⟨max 1 (A / ε), le_max_left _ _, fun ξ hξ ↦ ?_⟩
  refine (norm_lower_le c (n + 1) ((le_max_left _ _).trans hξ)).trans ?_
  rw [← hA, Nat.add_sub_cancel, pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hε).mp ((le_max_right _ _).trans hξ))
    (by positivity)

/-- **Ellipticity gives the high-frequency lower bound**: if `P(∂)` is elliptic of order
`m ≥ 1`, there are `C > 0` and `R ≥ 1` with `|P(ξ)| ≥ C |ξ|^m` whenever `|ξ| ≥ R`. -/
theorem IsElliptic.exists_lower_bound {c : (Fin d → ℕ) → 𝕜} {m : ℕ} (hm : 0 < m)
    (hc : IsElliptic c m) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ξ : E, R ≤ ‖ξ‖ → C * ‖ξ‖ ^ m ≤ ‖symbol c m ξ‖ := by
  obtain ⟨C, hC, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    (continuous_principal c m).norm.continuousOn
    fun ω hω ↦ norm_pos_iff.mpr (hc ω (ne_zero_of_mem_unit_sphere ⟨ω, hω⟩))
  obtain ⟨R, hR, hlow⟩ := exists_norm_lower_le_mul c m (half_pos hC)
  have _ := hm
  refine ⟨C / 2, R, half_pos hC, hR, fun ξ hξ ↦ ?_⟩
  have hξ0 : ‖ξ‖ ≠ 0 := (zero_lt_one.trans_le (hR.trans hξ)).ne'
  have hprin : C * ‖ξ‖ ^ m ≤ ‖principal c m ξ‖ := by
    have h := hmin (‖ξ‖⁻¹ • ξ) (by simp [norm_smul, hξ0])
    conv_rhs => rw [← smul_inv_smul₀ hξ0 ξ, principal_smul, norm_mul, norm_pow,
      RCLike.norm_ofReal, abs_norm, mul_comm]
    gcongr
  have h := norm_sub_le (principal c m ξ + lower c m ξ) (lower c m ξ)
  rw [add_sub_cancel_right] at h
  rw [symbol_eq_principal_add_lower]
  linarith [hlow ξ hξ]

/-- **Rescaled lower bound**: if `P(∂)` is elliptic of order `m ≥ 1` and `a > 0`, there are
`C > 0` and `R ≥ 1` with `|P(aξ)| ≥ C |ξ|^m` whenever `|ξ| ≥ R` (used for the Fourier symbol
`P(2πiξ)` in Mathlib's normalisation of the Fourier transform). -/
theorem IsElliptic.exists_lower_bound_smul {c : (Fin d → ℕ) → 𝕜} {m : ℕ} (hm : 0 < m)
    (hc : IsElliptic c m) {a : ℝ} (ha : 0 < a) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ξ : E, R ≤ ‖ξ‖ → C * ‖ξ‖ ^ m ≤ ‖symbol c m (a • ξ)‖ := by
  obtain ⟨C, R, hC, hR, hQ⟩ := hc.exists_lower_bound hm
  refine ⟨C * a ^ m, max 1 (R / a), by positivity, le_max_left _ _, fun ξ hξ ↦ ?_⟩
  have hn : ‖a • ξ‖ = a * ‖ξ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hR' : R ≤ ‖a • ξ‖ := by
    rw [hn]
    have := le_trans (le_max_right _ _) hξ
    rwa [div_le_iff₀ ha, mul_comm] at this
  have := hQ _ hR'
  rw [hn, mul_pow] at this
  linarith

/-- **The high-frequency lower bound gives ellipticity**: if `|P(ξ)| ≥ C |ξ|^m` for `|ξ| ≥ R`
with `C > 0`, then `P_m(ξ) ≠ 0` for every `ξ ≠ 0`. -/
theorem isElliptic_of_lower_bound {c : (Fin d → ℕ) → 𝕜} {m : ℕ} {C R : ℝ} (hC : 0 < C)
    (h : ∀ ξ : E, R ≤ ‖ξ‖ → C * ‖ξ‖ ^ m ≤ ‖symbol c m ξ‖) : IsElliptic c m := by
  intro ξ hξ h0
  obtain ⟨R', hR', hlow⟩ := exists_norm_lower_le_mul c m (half_pos hC)
  have hr : 0 < max R R' := zero_lt_one.trans_le (hR'.trans (le_max_right _ _))
  set η : E := (max R R' * ‖ξ‖⁻¹) • ξ
  have hη : ‖η‖ = max R R' := by
    rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hr.le,
      inv_mul_cancel_right₀ (norm_ne_zero_iff.mpr hξ)]
  have h1 := h η (hη ▸ le_max_left _ _)
  have h2 := hlow η (hη ▸ le_max_right _ _)
  rw [symbol_eq_principal_add_lower, principal_smul, h0, mul_zero, zero_add] at h1
  have h3 : 0 < C * ‖η‖ ^ m := by rw [hη]; positivity
  linarith

/-- **Characterisation of ellipticity** (`m ≥ 1`): `P(∂)` is elliptic iff there are `C, R > 0`
with `|P(ξ)| ≥ C |ξ|^m` for all `|ξ| ≥ R`. -/
theorem isElliptic_iff (c : (Fin d → ℕ) → 𝕜) {m : ℕ} (hm : 0 < m) :
    IsElliptic c m ↔
      ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ξ : E, R ≤ ‖ξ‖ → C * ‖ξ‖ ^ m ≤ ‖symbol c m ξ‖ := by
  constructor
  · intro hc
    obtain ⟨C, R, hC, hR, h⟩ := hc.exists_lower_bound hm
    exact ⟨C, R, hC, lt_of_lt_of_le zero_lt_one hR, h⟩
  · rintro ⟨C, R, hC, -, h⟩
    exact isElliptic_of_lower_bound hC h

end symbol

/-! ### The Fourier symbol `P(iξ)` of a real operator -/

/-- The coefficients `c_α i^{|α|}` of the Fourier symbol `Q(ξ) = P(iξ) = Σ c_α i^{|α|} ξ^α`. -/
def fourierCoeff (c : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) : ℂ :=
  (c α : ℂ) * Complex.I ^ degree α

/-- `principal (fourierCoeff c) m ξ` equals `Complex.I ^ m * ((principal c m ξ : ℝ) : ℂ)`. -/
theorem principal_fourierCoeff (c : (Fin d → ℕ) → ℝ) (m : ℕ) (ξ : E) :
    principal (fourierCoeff c) m ξ = Complex.I ^ m * ((principal c m ξ : ℝ) : ℂ) := by
  unfold principal
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun α hα ↦ ?_
  rw [mem_indicesEq] at hα
  unfold fourierCoeff
  rw [hα]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [mul_comm ((c α : ℝ) : ℂ), mul_assoc]
  rfl

/-- The Fourier symbol of an elliptic real operator is elliptic. -/
theorem isElliptic_fourierCoeff {c : (Fin d → ℕ) → ℝ} {m : ℕ} (hc : IsElliptic c m) :
    IsElliptic (fourierCoeff c) m := by
  intro ξ hξ
  rw [principal_fourierCoeff]
  refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
  exact_mod_cast hc ξ hξ

end EllipticSymbol

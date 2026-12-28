import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Order.Compact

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

/-- **Ellipticity gives the high-frequency lower bound**: if `P(∂)` is elliptic of order
`m ≥ 1`, there are `C > 0` and `R ≥ 1` with `|P(ξ)| ≥ C |ξ|^m` whenever `|ξ| ≥ R`. -/
theorem IsElliptic.exists_lower_bound {c : (Fin d → ℕ) → 𝕜} {m : ℕ} (hm : 0 < m)
    (hc : IsElliptic c m) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ ξ : E, R ≤ ‖ξ‖ → C * ‖ξ‖ ^ m ≤ ‖symbol c m ξ‖ := by
  set S : Set E := Metric.sphere (0 : E) 1 with hS
  by_cases hne : S.Nonempty
  · -- minimum of `|P_m|` on the unit sphere
    obtain ⟨ω₀, hω₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
      (continuous_principal c m).norm.continuousOn
    have hω₀ne : ω₀ ≠ 0 := by
      intro h
      rw [mem_sphere_zero_iff_norm] at hω₀
      rw [h, norm_zero] at hω₀
      exact zero_ne_one hω₀
    set c₀ : ℝ := ‖principal c m ω₀‖ with hc₀
    have hc₀pos : 0 < c₀ := norm_pos_iff.mpr (hc ω₀ hω₀ne)
    set C₁ : ℝ := ∑ α ∈ indicesLT d m, ‖c α‖ with hC₁
    have hC₁nn : 0 ≤ C₁ := sum_nonneg fun α _ ↦ norm_nonneg _
    refine ⟨c₀ / 2, max 1 (2 * C₁ / c₀), by positivity, le_max_left _ _, fun ξ hξ ↦ ?_⟩
    have hξ1 : 1 ≤ ‖ξ‖ := le_trans (le_max_left _ _) hξ
    have hξ2 : 2 * C₁ / c₀ ≤ ‖ξ‖ := le_trans (le_max_right _ _) hξ
    have hξpos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ1
    have hξne : ξ ≠ 0 := norm_pos_iff.mp hξpos
    -- `ω = ξ / |ξ|` lies on the sphere
    set ω : E := ‖ξ‖⁻¹ • ξ with hω
    have hωS : ω ∈ S := by
      rw [hS, mem_sphere_zero_iff_norm, hω, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hξpos.ne']
    have hξω : ξ = ‖ξ‖ • ω := by
      rw [hω, smul_smul, mul_inv_cancel₀ hξpos.ne', one_smul]
    -- the principal part is large
    have hprin : c₀ * ‖ξ‖ ^ m ≤ ‖principal c m ξ‖ := by
      have h1 : c₀ ≤ ‖principal c m ω‖ := hmin hωS
      have h2 : principal c m ξ = (‖ξ‖ : 𝕜) ^ m * principal c m ω := by
        conv_lhs => rw [hξω]
        rw [principal_smul]
      rw [h2, norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    -- the lower-order part is small
    have hlow : ‖lower c m ξ‖ ≤ C₁ * ‖ξ‖ ^ (m - 1) := norm_lower_le c m hξ1
    have hpow : ‖ξ‖ ^ m = ‖ξ‖ ^ (m - 1) * ‖ξ‖ := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hC₁le : C₁ ≤ c₀ / 2 * ‖ξ‖ := by
      have := mul_le_mul_of_nonneg_left hξ2 hc₀pos.le
      rw [mul_div_cancel₀ _ hc₀pos.ne'] at this
      linarith
    calc c₀ / 2 * ‖ξ‖ ^ m
        = c₀ * ‖ξ‖ ^ m - c₀ / 2 * ‖ξ‖ * ‖ξ‖ ^ (m - 1) := by rw [hpow]; ring
      _ ≤ ‖principal c m ξ‖ - C₁ * ‖ξ‖ ^ (m - 1) := by
          have := mul_le_mul_of_nonneg_right hC₁le (pow_nonneg hξpos.le (m - 1))
          linarith
      _ ≤ ‖principal c m ξ‖ - ‖lower c m ξ‖ := by linarith
      _ ≤ ‖principal c m ξ + lower c m ξ‖ := by
          have := norm_sub_le (principal c m ξ + lower c m ξ) (lower c m ξ)
          rw [add_sub_cancel_right] at this
          linarith
      _ = ‖symbol c m ξ‖ := by rw [symbol_eq_principal_add_lower]
  · -- the sphere is empty: every vector is zero and the claim is vacuous
    refine ⟨1, 1, one_pos, le_rfl, fun ξ hξ ↦ ?_⟩
    exfalso
    have hξpos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ
    apply hne
    refine ⟨‖ξ‖⁻¹ • ξ, ?_⟩
    rw [hS, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hξpos.ne']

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
  calc C * a ^ m * ‖ξ‖ ^ m = C * (a ^ m * ‖ξ‖ ^ m) := by ring
    _ ≤ _ := this

/-- **The high-frequency lower bound gives ellipticity**: if `|P(ξ)| ≥ C |ξ|^m` for `|ξ| ≥ R`
with `C > 0`, then `P_m(ξ) ≠ 0` for every `ξ ≠ 0`. -/
theorem isElliptic_of_lower_bound {c : (Fin d → ℕ) → 𝕜} {m : ℕ} {C R : ℝ} (hC : 0 < C)
    (h : ∀ ξ : E, R ≤ ‖ξ‖ → C * ‖ξ‖ ^ m ≤ ‖symbol c m ξ‖) : IsElliptic c m := by
  intro ξ hξ
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set ω : E := ‖ξ‖⁻¹ • ξ with hω
  have hωn : ‖ω‖ = 1 := by
    rw [hω, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξpos.ne']
  have hξω : ξ = ‖ξ‖ • ω := by
    rw [hω, smul_smul, mul_inv_cancel₀ hξpos.ne', one_smul]
  set C₁ : ℝ := ∑ α ∈ indicesLT d m, ‖c α‖ with hC₁
  have hC₁nn : 0 ≤ C₁ := sum_nonneg fun α _ ↦ norm_nonneg _
  -- a large radius `r`
  set r : ℝ := max (max R 1) (2 * C₁ / C + 1) with hr
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hrR : R ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hrC : 2 * C₁ / C + 1 ≤ r := le_max_right _ _
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hrω : ‖r • ω‖ = r := by rw [norm_smul, hωn, mul_one, Real.norm_eq_abs, abs_of_pos hrpos]
  have hbound := h (r • ω) (by rw [hrω]; exact hrR)
  rw [hrω] at hbound
  -- `|P_m(ω)| ≥ C/2 > 0`
  have hlow : ‖lower c m (r • ω)‖ ≤ C₁ * r ^ (m - 1) := by
    have := norm_lower_le c m (ξ := r • ω) (by rw [hrω]; exact hr1)
    rwa [hrω] at this
  have hprin : ‖principal c m (r • ω)‖ = r ^ m * ‖principal c m ω‖ := by
    rw [principal_smul, norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos hrpos]
  have hsplit : ‖symbol c m (r • ω)‖ ≤ ‖principal c m (r • ω)‖ + ‖lower c m (r • ω)‖ := by
    rw [symbol_eq_principal_add_lower]; exact norm_add_le _ _
  have hpow : r ^ m = r ^ (m - 1) * r ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exact Or.inr hm
    · exact Or.inl (by rw [← pow_succ, Nat.sub_add_cancel hm])
  have hpos : 0 < ‖principal c m ω‖ := by
    rcases hpow with hpow | hm0
    · -- `C r^m ≤ r^m |P_m(ω)| + C₁ r^{m-1}` and `C₁ r^{m-1} ≤ (C/2) r^m`
      have hC₁' : C₁ ≤ C / 2 * r := by
        have : 2 * C₁ / C ≤ r := by linarith
        rw [div_le_iff₀ hC] at this
        linarith
      have h1 : C₁ * r ^ (m - 1) ≤ C / 2 * r ^ m := by
        calc C₁ * r ^ (m - 1) ≤ (C / 2 * r) * r ^ (m - 1) :=
              mul_le_mul_of_nonneg_right hC₁' (pow_nonneg hrpos.le _)
          _ = C / 2 * r ^ m := by rw [hpow]; ring
      have hrm : 0 < r ^ m := pow_pos hrpos m
      have h2 : r ^ m * (C / 2) ≤ r ^ m * ‖principal c m ω‖ := by linarith
      have h3 : C / 2 ≤ ‖principal c m ω‖ := le_of_mul_le_mul_left h2 hrm
      linarith
    · -- `m = 0`: no lower-order terms, `P = P_m` is constant
      subst hm0
      have hlow0 : lower c 0 (r • ω) = 0 := by
        unfold lower
        refine sum_eq_zero fun α hα ↦ ?_
        rw [mem_indicesLT] at hα
        exact absurd hα (Nat.not_lt_zero _)
      rw [symbol_eq_principal_add_lower, hlow0, add_zero, hprin] at hbound
      simp only [pow_zero, one_mul, mul_one] at hbound
      linarith
  have : principal c m ξ = (‖ξ‖ : 𝕜) ^ m * principal c m ω := by
    conv_lhs => rw [hξω]
    rw [principal_smul]
  rw [this]
  refine mul_ne_zero (pow_ne_zero _ ?_) (norm_pos_iff.mp hpos)
  exact_mod_cast hξpos.ne'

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

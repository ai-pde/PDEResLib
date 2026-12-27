import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.MetricSpace.Basic
import PDEResLib.Toolkit.DeclarationCompatibility
import PDEResLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces

/-!
# Hölder seminorms and norms, and their interpolation

For `u : X → ℝ` on a metric space `X` and `A ⊆ X` we define, with values in `ℝ≥0∞`
(so that no finiteness assumption is needed to *state* the inequalities):

* `HolderSpace.holderSeminorm γ u A = [u]_{C^{0,γ}(A)} = sup_{x ≠ y ∈ A} |u x − u y| / |x − y|^γ`;
* `HolderSpace.supENorm u A = ‖u‖_{C(A)} = sup_{x ∈ A} |u x|`;
* `HolderSpace.holderENorm γ u A = ‖u‖_{C^{0,γ}(A)} = ‖u‖_{C(A)} + [u]_{C^{0,γ}(A)}`
  (Evans §5.1).

Main results:

* `HolderSpace.holderSeminorm_interpolate` —
  `[u]_{C^{0,θα₁+(1−θ)α₂}} ≤ [u]_{C^{0,α₁}}^θ [u]_{C^{0,α₂}}^{1−θ}` for `0 ≤ θ ≤ 1`;
* `HolderSpace.rpow_mul_rpow_add_le` — the two-term Hölder inequality
  `aˢ b^{1−s} + cˢ d^{1−s} ≤ (a + c)ˢ (b + d)^{1−s}` in `ℝ≥0∞`;
* `HolderSpace.holderENorm_interpolate` — Evans Ch. 5, Problem 2:
  `‖u‖_{C^{0,γ}} ≤ ‖u‖_{C^{0,β}}^{(1−γ)/(1−β)} ‖u‖_{C^{0,1}}^{(γ−β)/(1−β)}` for `0 < β < γ ≤ 1`.
-/

open ENNReal

namespace HolderSpace

variable {X : Type*} [MetricSpace X]

/-- The Hölder seminorm `[u]_{C^{0,γ}(A)} = sup_{x ≠ y ∈ A} |u x − u y| / |x − y|^γ`
(as an extended nonnegative real). -/
noncomputable def holderSeminorm (γ : ℝ) (u : X → ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ (x) (_ : x ∈ A) (y) (_ : y ∈ A) (_ : x ≠ y), edist (u x) (u y) / edist x y ^ γ

/-- The sup norm `‖u‖_{C(A)} = sup_{x ∈ A} |u x|` (as an extended nonnegative real). -/
noncomputable def supENorm (u : X → ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ (x) (_ : x ∈ A), ‖u x‖ₑ

/-- The Hölder norm `‖u‖_{C^{0,γ}(A)} = ‖u‖_{C(A)} + [u]_{C^{0,γ}(A)}`. -/
noncomputable def holderENorm (γ : ℝ) (u : X → ℝ) (A : Set X) : ℝ≥0∞ :=
  supENorm u A + holderSeminorm γ u A

/-- Each Hölder quotient of `u` on `A` is bounded above by the Hölder seminorm. -/
theorem le_holderSeminorm {γ : ℝ} {u : X → ℝ} {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : edist (u x) (u y) / edist x y ^ γ ≤ holderSeminorm γ u A := by
  unfold holderSeminorm
  exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup_of_le hxy le_rfl))

/-- A bound on all Hölder quotients of `u` on `A` bounds the Hölder seminorm. -/
theorem holderSeminorm_le {γ : ℝ} {u : X → ℝ} {A : Set X} {M : ℝ≥0∞}
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → edist (u x) (u y) / edist x y ^ γ ≤ M) :
    holderSeminorm γ u A ≤ M := by
  unfold holderSeminorm
  exact iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => h x hx y hy hxy

/-- Pointwise interpolation of difference quotients:
`D / e^{θα₁+(1−θ)α₂} = (D / e^{α₁})^θ (D / e^{α₂})^{1−θ}` for `0 < e < ∞`. -/
theorem div_rpow_interpolate {D e : ℝ≥0∞} (he0 : e ≠ 0) (heT : e ≠ ⊤) {θ α₁ α₂ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    D / e ^ (θ * α₁ + (1 - θ) * α₂) = (D / e ^ α₁) ^ θ * (D / e ^ α₂) ^ (1 - θ) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
    ← ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ hθ0, ENNReal.mul_rpow_of_nonneg _ _ h1θ,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have hD : D = D ^ θ * D ^ (1 - θ) := by
    rw [← ENNReal.rpow_add_of_nonneg θ (1 - θ) hθ0 h1θ, add_sub_cancel, ENNReal.rpow_one]
  have he : e ^ (-(θ * α₁ + (1 - θ) * α₂)) = e ^ (-α₁ * θ) * e ^ (-α₂ * (1 - θ)) := by
    rw [← ENNReal.rpow_add (-α₁ * θ) (-α₂ * (1 - θ)) he0 heT]; congr 1; ring
  rw [he]
  conv_lhs => rw [hD]
  ring

/-- **Interpolation of Hölder seminorms**:
`[u]_{C^{0,θα₁+(1−θ)α₂}(A)} ≤ [u]_{C^{0,α₁}(A)}^θ [u]_{C^{0,α₂}(A)}^{1−θ}` for `0 ≤ θ ≤ 1`. -/
theorem holderSeminorm_interpolate (u : X → ℝ) (A : Set X) {θ α₁ α₂ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    holderSeminorm (θ * α₁ + (1 - θ) * α₂) u A ≤
      holderSeminorm α₁ u A ^ θ * holderSeminorm α₂ u A ^ (1 - θ) := by
  refine holderSeminorm_le fun x hx y hy hxy => ?_
  rw [div_rpow_interpolate (edist_pos.mpr hxy).ne' (edist_ne_top x y) hθ0 hθ1]
  exact mul_le_mul' (ENNReal.rpow_le_rpow (le_holderSeminorm hx hy hxy) hθ0)
    (ENNReal.rpow_le_rpow (le_holderSeminorm hx hy hxy) (by linarith))

/-- **Two-term Hölder inequality** in `ℝ≥0∞`:
`aˢ b^{1−s} + cˢ d^{1−s} ≤ (a + c)ˢ (b + d)^{1−s}` for `0 ≤ s ≤ 1`. -/
theorem rpow_mul_rpow_add_le {a b c d : ℝ≥0∞} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    a ^ s * b ^ (1 - s) + c ^ s * d ^ (1 - s) ≤ (a + c) ^ s * (b + d) ^ (1 - s) := by
  rcases hs0.eq_or_lt with rfl | hs0'
  · simp
  rcases hs1.eq_or_lt with rfl | hs1'
  · simp
  have h1s : 0 < 1 - s := by linarith
  have hconj : (1 / s).HolderConjugate (1 / (1 - s)) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ hs0']; linarith
    · simp only [one_div, inv_inv]; ring
  have h := ENNReal.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin 2))
    ![a ^ s, c ^ s] ![b ^ (1 - s), d ^ (1 - s)] hconj
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hs0'.ne', mul_one_div_cancel h1s.ne',
    ENNReal.rpow_one, one_div_one_div] at h
  exact h

/-- **Interpolation of Hölder norms** (Evans Ch. 5, Problem 2): for `β < γ ≤ 1` (the source's
`0 < β` is not needed),
`‖u‖_{C^{0,γ}(A)} ≤ ‖u‖_{C^{0,β}(A)}^{(1−γ)/(1−β)} ‖u‖_{C^{0,1}(A)}^{(γ−β)/(1−β)}`. -/
theorem holderENorm_interpolate (u : X → ℝ) (A : Set X) {β γ : ℝ} (hβγ : β < γ)
    (hγ : γ ≤ 1) :
    holderENorm γ u A ≤
      holderENorm β u A ^ ((1 - γ) / (1 - β)) * holderENorm 1 u A ^ ((γ - β) / (1 - β)) := by
  have h1β : 0 < 1 - β := by linarith
  set t : ℝ := (γ - β) / (1 - β) with htdef
  have ht0 : 0 ≤ t := div_nonneg (by linarith) h1β.le
  have ht1 : t ≤ 1 := by rw [htdef, div_le_one h1β]; linarith
  have h1t : (1 - γ) / (1 - β) = 1 - t := by
    rw [htdef]; field_simp; ring
  have hγ' : γ = (1 - t) * β + (1 - (1 - t)) * 1 := by
    rw [_root_.sub_sub_cancel, mul_one, htdef]; field_simp; ring
  have hsemi : holderSeminorm γ u A ≤ holderSeminorm β u A ^ (1 - t) * holderSeminorm 1 u A ^ t := by
    have := holderSeminorm_interpolate u A (θ := 1 - t) (α₁ := β) (α₂ := 1) (by linarith) (by linarith)
    rw [← hγ', _root_.sub_sub_cancel] at this
    exact this
  have hsup : supENorm u A = supENorm u A ^ (1 - t) * supENorm u A ^ t := by
    rw [← ENNReal.rpow_add_of_nonneg (1 - t) t (by linarith) ht0, sub_add_cancel, ENNReal.rpow_one]
  rw [h1t]
  calc holderENorm γ u A = supENorm u A + holderSeminorm γ u A := rfl
    _ ≤ supENorm u A ^ (1 - t) * supENorm u A ^ t
          + holderSeminorm β u A ^ (1 - t) * holderSeminorm 1 u A ^ t := by
        rw [← hsup]; exact add_le_add le_rfl hsemi
    _ ≤ (supENorm u A + holderSeminorm β u A) ^ (1 - t)
          * (supENorm u A + holderSeminorm 1 u A) ^ t := by
        have := rpow_mul_rpow_add_le (a := supENorm u A) (b := supENorm u A)
          (c := holderSeminorm β u A) (d := holderSeminorm 1 u A) (s := 1 - t)
          (by linarith) (by linarith)
        rw [_root_.sub_sub_cancel] at this
        exact this
    _ = holderENorm β u A ^ (1 - t) * holderENorm 1 u A ^ t := rfl

end HolderSpace

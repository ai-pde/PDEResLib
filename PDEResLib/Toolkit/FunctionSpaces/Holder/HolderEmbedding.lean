import PDEResLib.Toolkit.FunctionSpaces.Holder.HolderNormAlgebra

/-!
# Embedding of Hölder spaces: `C^{0,α}(A) ⊂ C^{0,β}(A)` for `β ≤ α`

For the extended-real Hölder quantities of `HolderSeminorm` on an arbitrary subset `A` of a
metric space (no boundedness of `A` is needed, the sup norm compensates for large distances):

* `HolderSpace.holderSeminorm_le_two_mul_supENorm_add_holderSeminorm` —
  `[u]_{C^{0,β}(A)} ≤ 2 ‖u‖_{C(A)} + [u]_{C^{0,α}(A)}` for `0 ≤ β ≤ α`
  (split `|x − y| ≤ 1`, where `|x−y|^α ≤ |x−y|^β`, and `|x − y| ≥ 1`, where `|x−y|^β ≥ 1`);
* `HolderSpace.holderENorm_le_three_mul_holderENorm` — `‖u‖_{C^{0,β}(A)} ≤ 3 ‖u‖_{C^{0,α}(A)}`;
* `HolderSpace.holderENorm_ne_top_of_le` — `u ∈ C^{0,α}(A)` implies `u ∈ C^{0,β}(A)`
  (Evans §5.1: `C^{0,1}(Ū) ⊂ C^{0,β}(Ū)`).
-/

open ENNReal

namespace HolderSpace

variable {X : Type*} [MetricSpace X] {A : Set X} {u : X → ℝ}

/-- Pointwise form of the embedding: for `x ≠ y` and `0 ≤ β ≤ α`,
`|u x − u y| / |x − y|^β ≤ 2 ‖u‖_{C(A)} + [u]_{C^{0,α}(A)}`. -/
theorem edist_div_rpow_le_two_mul_supENorm_add_holderSeminorm {α β : ℝ} (hβ0 : 0 ≤ β)
    (hβα : β ≤ α) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    edist (u x) (u y) / edist x y ^ β ≤ 2 * supENorm u A + holderSeminorm α u A := by
  rcases le_total (edist x y) 1 with hd | hd
  · -- `|x − y| ≤ 1`: `|x−y|^α ≤ |x−y|^β`, so the `β`-quotient is at most the `α`-quotient
    calc edist (u x) (u y) / edist x y ^ β
        ≤ edist (u x) (u y) / edist x y ^ α :=
          ENNReal.div_le_div_left (ENNReal.rpow_le_rpow_of_exponent_ge hd hβα) _
      _ ≤ holderSeminorm α u A := le_holderSeminorm hx hy hxy
      _ ≤ 2 * supENorm u A + holderSeminorm α u A := le_add_self
  · -- `|x − y| ≥ 1`: `|x−y|^β ≥ 1`, so the quotient is at most `|u x − u y| ≤ 2 sup |u|`
    have h1 : (1 : ℝ≥0∞) ≤ edist x y ^ β := by
      have := ENNReal.rpow_le_rpow_of_exponent_le hd hβ0
      rwa [ENNReal.rpow_zero] at this
    calc edist (u x) (u y) / edist x y ^ β
        ≤ edist (u x) (u y) / 1 := ENNReal.div_le_div_left h1 _
      _ = edist (u x) (u y) := div_one _
      _ ≤ ‖u x‖ₑ + ‖u y‖ₑ := by rw [eDist_eq_eNorm_sub]; exact eNorm_sub_le
      _ ≤ supENorm u A + supENorm u A := add_le_add (le_supENorm hx) (le_supENorm hy)
      _ = 2 * supENorm u A := (two_mul _).symm
      _ ≤ 2 * supENorm u A + holderSeminorm α u A := le_self_add

/-- **Hölder embedding, seminorm form**: `[u]_{C^{0,β}(A)} ≤ 2 ‖u‖_{C(A)} + [u]_{C^{0,α}(A)}` for
`0 ≤ β ≤ α`, on any subset `A` of a metric space. -/
theorem holderSeminorm_le_two_mul_supENorm_add_holderSeminorm {α β : ℝ} (hβ0 : 0 ≤ β)
    (hβα : β ≤ α) :
    holderSeminorm β u A ≤ 2 * supENorm u A + holderSeminorm α u A :=
  holderSeminorm_le fun _ hx _ hy hxy ↦
    edist_div_rpow_le_two_mul_supENorm_add_holderSeminorm hβ0 hβα hx hy hxy

/-- **Hölder embedding, norm form**: `‖u‖_{C^{0,β}(A)} ≤ 3 ‖u‖_{C^{0,α}(A)}` for `0 ≤ β ≤ α`. -/
theorem holderENorm_le_three_mul_holderENorm {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    holderENorm β u A ≤ 3 * holderENorm α u A := by
  have h := holderSeminorm_le_two_mul_supENorm_add_holderSeminorm (u := u) (A := A) hβ0 hβα
  calc holderENorm β u A = supENorm u A + holderSeminorm β u A := rfl
    _ ≤ supENorm u A + (2 * supENorm u A + holderSeminorm α u A) := add_le_add le_rfl h
    _ = 3 * supENorm u A + holderSeminorm α u A := by ring
    _ ≤ 3 * supENorm u A + 3 * holderSeminorm α u A :=
        add_le_add le_rfl
          (le_mul_of_one_le_left (zero_le : (0 : ℝ≥0∞) ≤ holderSeminorm α u A) (by norm_num))
    _ = 3 * holderENorm α u A := by rw [holderENorm, mul_add]

/-- `C^{0,α}(A) ⊂ C^{0,β}(A)` for `0 ≤ β ≤ α`: a finite `C^{0,α}` norm forces a finite
`C^{0,β}` norm. -/
theorem holderENorm_ne_top_of_le {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α)
    (hu : holderENorm α u A ≠ ⊤) : holderENorm β u A ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hu)
    (holderENorm_le_three_mul_holderENorm hβ0 hβα)

end HolderSpace

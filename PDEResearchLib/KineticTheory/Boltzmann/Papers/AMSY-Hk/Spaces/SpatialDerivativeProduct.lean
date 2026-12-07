import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace

/-! # Spatial Leibniz rule on the modes in AMSY Proposition 3.4 -/

open PDEResLib
open scoped PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

/-- The absolute value of `(n i : ℝ)` is bounded above by `TorusSobolev.bracket n`. -/
private theorem abs_intCast_le_torusBracket (n : Λ) (i : Fin 3) :
    |(n i : ℝ)| ≤ TorusSobolev.bracket n := by
  refine le_of_sq_le_sq ?_ (TorusSobolev.bracket_pos n).le
  rw [sq_abs, TorusSobolev.bracket_sq, TorusSobolev.normSq]
  exact (Finset.single_le_sum (f := fun j : Fin 3 => (n j : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

/-- The norm of `SpatialDerivative.symbol (some (.inl i)) n` is bounded above by `(2 * Real.pi) *
TorusSobolev.bracket n`. -/
private theorem norm_first_symbol_le (n : Λ) (i : Fin 3) :
    ‖SpatialDerivative.symbol (some (.inl i)) n‖ ≤
      (2 * Real.pi) * TorusSobolev.bracket n := by
  have hp : 0 ≤ 2 * Real.pi := by positivity
  have h :
      ‖(2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ))‖ =
        (2 * Real.pi) * |(n i : ℝ)| := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_two,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
  exact h.le.trans (mul_le_mul_of_nonneg_left (abs_intCast_le_torusBracket n i) hp)

/-- One spatial derivative on a Fourier mode costs one spatial bracket. -/
theorem SpatialDerivative.norm_symbol_le (a : SpatialDerivative) (n : Λ) :
    ‖a.symbol n‖ ≤ ((2 * Real.pi) * TorusSobolev.bracket n) ^ a.order := by
  rcases a with _ | (i | ij)
  · simp [SpatialDerivative.symbol, SpatialDerivative.order]
  · simpa only [SpatialDerivative.order, pow_one] using norm_first_symbol_le n i
  · change ‖SpatialDerivative.symbol (some (.inl ij.val.1)) n *
        SpatialDerivative.symbol (some (.inl ij.val.2)) n‖ ≤ _ ^ (2 : ℕ)
    rw [norm_mul, pow_two]
    exact mul_le_mul (norm_first_symbol_le n _) (norm_first_symbol_le n _)
      (norm_nonneg _) (mul_nonneg (by positivity) (TorusSobolev.bracket_pos n).le)

/-- After subtracting the term with both spatial derivatives on the second
input, the Fourier symbol has three Leibniz contributions. This includes
the multiplicity of the mixed term when both directions coincide. -/
theorem spatial_second_symbol_commutator
    (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}) (n m : Λ) :
    let a : SpatialDerivative := some (.inr ij)
    let i : SpatialDerivative := some (.inl ij.val.1)
    let j : SpatialDerivative := some (.inl ij.val.2)
    a.symbol (n + m) - a.symbol m =
      a.symbol n + i.symbol n * j.symbol m + j.symbol n * i.symbol m := by
  dsimp [SpatialDerivative.symbol, Pi.add_apply]
  push_cast
  ring

end KineticTheory.Boltzmann.AMSY

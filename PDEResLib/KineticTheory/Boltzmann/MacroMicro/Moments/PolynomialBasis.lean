import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.SchwartzProjection

/-! # The thirteen velocity moments in the macroscopic transport equations -/

open MeasureTheory PDEResLib
open scoped ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

/-- Indices for the moments of (6.2) in AMUXY JFA 2012.
The three cross moments use the cyclic pairs (01,12,20). -/
abbrev MacroMomentIdx := Fin 3 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ Unit)))

namespace MacroMomentIdx

/-- Cubic transport of the energy mode. -/
def cubic (i : Fin 3) : MacroMomentIdx := .inl i

/-- Diagonal momentum transport. -/
def diagonal (i : Fin 3) : MacroMomentIdx := .inr (.inl i)

/-- The product of two successive velocity coordinates. -/
def cross (i : Fin 3) : MacroMomentIdx := .inr (.inr (.inl i))

/-- The linear velocity moment. -/
def linear (i : Fin 3) : MacroMomentIdx := .inr (.inr (.inr (.inl i)))

/-- The constant velocity moment. -/
def constant : MacroMomentIdx := .inr (.inr (.inr (.inr ())))

end MacroMomentIdx

/-- The velocity polynomials underlying the macroscopic tests. -/
def macroMomentPolynomial : MacroMomentIdx → Vel 3 → ℝ
  | .inl i => fun v ↦ v i * ‖v‖ ^ 2
  | .inr (.inl i) => fun v ↦ v i ^ 2
  | .inr (.inr (.inl i)) => fun v ↦ v i * v (i + 1)
  | .inr (.inr (.inr (.inl i))) => fun v ↦ v i
  | .inr (.inr (.inr (.inr ()))) => fun _ ↦ 1

/-- The moment polynomials have temperate growth. -/
private theorem hasTemperateGrowth_macroMomentPolynomial (i : MacroMomentIdx) :
    (macroMomentPolynomial i).HasTemperateGrowth := by
  have hc (j : Fin 3) : Function.HasTemperateGrowth (fun v : Vel 3 ↦ v j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth
  rcases i with i | i | i | i | ⟨⟩
  · exact (hc i).mul (Function.hasTemperateGrowth_norm_sq _)
  · exact (hc i).pow 2
  · exact (hc i).mul (hc (i + 1))
  · exact hc i
  · exact Function.HasTemperateGrowth.const 1

/-- Each polynomial moment is multiplied by the square root of the
equilibrium, so it is a Schwartz velocity test. -/
def macroMomentSchwartz (i : MacroMomentIdx) : 𝓢(Vel 3, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (macroMomentPolynomial i)
    (stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num))

/-- The moment functions are the moment polynomials times the square root of the Maxwellian. -/
@[simp] theorem macroMomentSchwartz_apply (i : MacroMomentIdx) (v : Vel 3) :
    macroMomentSchwartz i v = macroMomentPolynomial i v * stdMaxwellian 3 v ^ (1 / 2 : ℝ) := by
  rw [macroMomentSchwartz, SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_macroMomentPolynomial i)]
  simp [smul_eq_mul]

/-- Synthesize a polynomial from its thirteen coefficients. -/
def macroMomentExpansion (a : MacroMomentIdx → ℝ) (v : Vel 3) : ℝ :=
  ∑ i, a i * macroMomentPolynomial i v

/-- The moment expansion grouped by the type of polynomial. -/
private theorem macroMomentExpansion_eq (a : MacroMomentIdx → ℝ) (v : Vel 3) :
    macroMomentExpansion a v =
      (∑ i, a (MacroMomentIdx.cubic i) * (v i * ‖v‖ ^ 2)) +
      (∑ i, a (MacroMomentIdx.diagonal i) * v i ^ 2) +
      (∑ i, a (MacroMomentIdx.cross i) * (v i * v (i + 1))) +
      (∑ i, a (MacroMomentIdx.linear i) * v i) + a MacroMomentIdx.constant := by
  simp only [macroMomentExpansion, Fintype.sum_sum_type, macroMomentPolynomial,
    Fintype.sum_unique, default, mul_one, MacroMomentIdx.cubic, MacroMomentIdx.diagonal,
    MacroMomentIdx.cross, MacroMomentIdx.linear, MacroMomentIdx.constant]
  ring

/-- In `Fin 3`, the cyclic successor differs from the element. -/
private theorem fin_three_succ_ne (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

/-- The moment expansion along a coordinate axis is a cubic polynomial. -/
private theorem macroMomentExpansion_axis (a : MacroMomentIdx → ℝ) (j : Fin 3) (t : ℝ) :
    macroMomentExpansion a (EuclideanSpace.single j t) =
      a (MacroMomentIdx.cubic j) * t ^ 3 + a (MacroMomentIdx.diagonal j) * t ^ 2 +
      a (MacroMomentIdx.linear j) * t + a MacroMomentIdx.constant := by
  let v : Vel 3 := EuclideanSpace.single j t
  have hC : (∑ i, a (MacroMomentIdx.cubic i) * (v i * ‖v‖ ^ 2)) =
      a (MacroMomentIdx.cubic j) * (t * t ^ 2) := by
    rw [Finset.sum_eq_single j]
    · simp [v, Real.norm_eq_abs, sq_abs]
    · intro i _ hi
      simp [v, Ne.symm hi]
    · simp
  have hD : (∑ i, a (MacroMomentIdx.diagonal i) * v i ^ 2) =
      a (MacroMomentIdx.diagonal j) * t ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro i _ hi
      simp [v, Ne.symm hi]
    · simp
  have hQ : (∑ i, a (MacroMomentIdx.cross i) * (v i * v (i + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = j
    · subst i
      simp [v]
    · simp [v, PiLp.single_apply, Ne.symm hi]
  have hL : (∑ i, a (MacroMomentIdx.linear i) * v i) = a (MacroMomentIdx.linear j) * t := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro i _ hi
      simp [v, Ne.symm hi]
    · simp
  change macroMomentExpansion a v = _
  rw [macroMomentExpansion_eq, hC, hD, hQ, hL]
  ring

/-- If all other coefficients vanish, the expansion at `e_j + e_{j+1}` is the coefficient of the
cross term. -/
private theorem macroMoment_cross_eq (a : MacroMomentIdx → ℝ)
    (hC : ∀ j, a (MacroMomentIdx.cubic j) = 0)
    (hD : ∀ j, a (MacroMomentIdx.diagonal j) = 0)
    (hL : ∀ j, a (MacroMomentIdx.linear j) = 0)
    (h₀ : a MacroMomentIdx.constant = 0) (j : Fin 3) :
    macroMomentExpansion a (EuclideanSpace.single j 1 + EuclideanSpace.single (j + 1) 1) =
      a (MacroMomentIdx.cross j) := by
  rw [macroMomentExpansion_eq]
  simp only [hC, hD, hL, h₀, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have hj (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hj j with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_three, PiLp.single_apply,
    PiLp.add_apply, show (0 : Fin 3) + 1 = 1 by rfl,
    show (1 : Fin 3) + 1 = 2 by rfl, show (2 : Fin 3) + 1 = 0 by rfl,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- A linear combination of the thirteen velocity polynomials vanishes
only if each coefficient vanishes. -/
theorem macroMomentExpansion_eq_zero {a : MacroMomentIdx → ℝ}
    (h : ∀ v, macroMomentExpansion a v = 0) : ∀ i, a i = 0 := by
  have h₀ : a MacroMomentIdx.constant = 0 := by
    simpa using (macroMomentExpansion_axis a 0 0).symm.trans (h _)
  have hAx (j : Fin 3) (t : ℝ) :
      a (MacroMomentIdx.cubic j) * t ^ 3 + a (MacroMomentIdx.diagonal j) * t ^ 2 +
        a (MacroMomentIdx.linear j) * t = 0 := by
    have hv := h (EuclideanSpace.single j t)
    rw [macroMomentExpansion_axis, h₀, add_zero] at hv
    exact hv
  have hCDL (j : Fin 3) :
      a (MacroMomentIdx.cubic j) = 0 ∧ a (MacroMomentIdx.diagonal j) = 0 ∧
        a (MacroMomentIdx.linear j) = 0 := by
    have h₁ := hAx j 1
    have h₂ := hAx j (-1)
    have h₃ := hAx j 2
    norm_num at h₁ h₂ h₃
    exact ⟨by linarith, by linarith, by linarith⟩
  have hQ (j : Fin 3) : a (MacroMomentIdx.cross j) = 0 := by
    rw [← macroMoment_cross_eq a (fun i ↦ (hCDL i).1) (fun i ↦ (hCDL i).2.1)
      (fun i ↦ (hCDL i).2.2) h₀]
    exact h _
  rintro (i | i | i | i | ⟨⟩)
  · exact (hCDL i).1
  · exact (hCDL i).2.1
  · exact hQ i
  · exact (hCDL i).2.2
  · exact h₀

/-- AMUXY JFA 2012 (6.2), linear independence of the Gaussian polynomial
velocity tests before taking the dual basis. -/
theorem linearIndependent_macroMomentSchwartz : LinearIndependent ℝ macroMomentSchwartz := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  apply macroMomentExpansion_eq_zero
  intro v
  have hv := congrArg (fun f : 𝓢(Vel 3, ℝ) ↦ f v) ha
  simp only [sum_apply, smul_apply, smul_eq_mul, macroMomentSchwartz_apply, zero_apply,
    ← mul_assoc, ← Finset.sum_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_right (Real.rpow_pos_of_pos (stdMaxwellian_pos _) _).ne'

end KineticTheory.Boltzmann

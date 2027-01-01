import PDEResLib.EllipticRegularity.Nonlocal.Schauder.Nonlinear

/-!
# The Schauder estimate for viscosity solutions of the fractional Laplace equation

For `λ = Λ` the extremal operators `𝓜⁺_σ` and `𝓜⁻_σ` coincide with a multiple of the fractional
Laplacian. Differences of viscosity solutions of `𝓜⁺_σ u = f` solve the same equation in the
viscosity sense, and so do the differences of every order. The estimate for differences of order
three follows without any smoothness of the solution.

## Main results

* `IsNonlocalViscSol.fwdDiff_of_eq`, `IsNonlocalViscSol.fwdDiff_iter_of_eq`: the equations for the
  differences.
* `exists_abs_fwdDiff_three_le_of_isNonlocalViscSol`: `|Δ_h³ u| ≤ C (A + F) |h|^{σ+α}`.
-/

open MeasureTheory Metric Set
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The two extremal operators coincide for `λ = Λ`. -/
theorem nonlocalPucciMinus_eq_nonlocalPucciPlus (σ lam : ℝ) (v : E → ℝ) (x : E) :
    nonlocalPucciMinus σ lam lam v x = nonlocalPucciPlus σ lam lam v x := by
  simp only [nonlocalPucciMinus_eq, nonlocalPucciPlus_eq, pucciMinusFn, pucciPlusFn]

/-- **Differences of viscosity solutions** of the linear equation solve the linear equation. -/
theorem IsNonlocalViscSol.fwdDiff_of_eq (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    (hf : ContinuousOn f Ω) (hu : IsNonlocalViscSol σ (nonlocalPucciPlus σ lam lam) f Ω u) {h : E}
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (hΩ : ∀ x ∈ Ω', x + h ∈ Ω) :
    IsNonlocalViscSol σ (nonlocalPucciPlus σ lam lam) (Δ_[h] f) Ω' (Δ_[h] u) := by
  obtain ⟨s1, s2⟩ := IsNonlocalViscSol.isNonlocalUpperSub_fwdDiff hd hσ0 hσ hl le_rfl
    (isNonlocalElliptic_nonlocalPucciPlus hd hσ0 hσ hl le_rfl Ω)
    (isTranslationInvariant_nonlocalPucciPlus σ lam lam) hf hu hΩ' hsub hΩ
  refine isNonlocalViscSol_iff.2 ⟨s1, ?_⟩
  simpa only [neg_neg, nonlocalPucciPlus_neg, nonlocalPucciMinus_eq_nonlocalPucciPlus] using s2.neg

/-- **Differences of every order** of viscosity solutions of the linear equation. -/
theorem IsNonlocalViscSol.fwdDiff_iter_of_eq (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 ≤ lam)
    {h : E} (m : ℕ) {R : ℝ} (hf : ContinuousOn f (ball 0 (R + m * ‖h‖)))
    (hu : IsNonlocalViscSol σ (nonlocalPucciPlus σ lam lam) f (ball 0 (R + m * ‖h‖)) u) :
    ContinuousOn (Δ_[h]^[m] f) (ball 0 R) ∧
      IsNonlocalViscSol σ (nonlocalPucciPlus σ lam lam) (Δ_[h]^[m] f) (ball 0 R) (Δ_[h]^[m] u) := by
  induction m generalizing R with
  | zero => simpa using And.intro hf hu
  | succ m ih =>
    have e : R + ((m + 1 : ℕ) : ℝ) * ‖h‖ = R + ‖h‖ + m * ‖h‖ := by push_cast; ring
    rw [e] at hf hu
    obtain ⟨h1, h2⟩ := ih hf hu
    have hsub : ball (0 : E) R ⊆ ball 0 (R + ‖h‖) :=
      ball_subset_ball (le_add_of_nonneg_right (norm_nonneg h))
    have hsh : ∀ x ∈ ball (0 : E) R, x + h ∈ ball (0 : E) (R + ‖h‖) := fun x hx ↦ by
      rw [mem_ball_zero_iff] at hx ⊢
      linarith [norm_add_le x h]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(h1.comp (by fun_prop) hsh).sub (h1.mono hsub),
      h2.fwdDiff_of_eq hd hσ0 hσ hl h1 isOpen_ball hsub hsh⟩

/-- **The Schauder estimate for viscosity solutions** of the fractional Laplace equation: if
`|u(x) − u(y)| ≤ A |x − y|^α` on `ℝᵈ` and `f` has the Hölder constant `F` in `B_1`, then
`|Δ_h³ u| ≤ C (A + F) |h|^{σ+α}` in `B_{1/2}` for small `h`. -/
theorem exists_abs_fwdDiff_three_le_of_isNonlocalViscSol (hd : 0 < d) {σ₀ α₀ : ℝ} (hl : 0 < lam)
    (hσ₀ : 0 < σ₀) (hα₀ : α₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (α A F : ℝ) (f u : E → ℝ), 0 < α → α ≤ α₀ →
      0 ≤ A → 0 ≤ F → IsNonlocalViscSol σ (nonlocalPucciPlus σ lam lam) f (ball 0 1) u →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      ∀ h : E, 3 * ‖h‖ < 1 / 4 → ∀ x ∈ ball (0 : E) (1 / 2),
        |Δ_[h]^[3] u x| ≤ C * (A + F) * ‖h‖ ^ (σ + α) := by
  obtain ⟨C, hC, key⟩ := exists_abs_fwdDiff_iter_le_rpow (d := d) (τ₀ := 2 + α₀) (m := 3) hd hl
    le_rfl hσ₀ (by norm_num) (by push_cast; linarith)
  refine ⟨C * 4, by positivity, fun σ hσ₀σ hσ α A F f u hα hαα₀ hA hF hu huA hfF h hh x hx ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ₀σ
  refine (key σ hσ₀σ hσ α (σ + α) A (4 * F) u (by linarith) (by linarith) le_rfl hA
    (by positivity) huA (fun k hk ↦ ?_) h (by exact_mod_cast hh) x hx).trans ?_
  swap
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [mul_nonneg hC.le hA]
  have hk' : 3 * ‖k‖ ≤ 1 / 4 := by exact_mod_cast hk
  have hsub : ball (0 : E) (3 / 4 + (3 : ℕ) * ‖k‖) ⊆ ball 0 1 :=
    ball_subset_ball (by push_cast; linarith)
  obtain ⟨-, h3⟩ := IsNonlocalViscSol.fwdDiff_iter_of_eq hd hσ0 hσ hl.le 3
    ((continuousOn_of_abs_sub_le_rpow hα hfF).mono hsub) (hu.mono hsub)
  have hb (x : E) (hx : x ∈ ball (0 : E) (3 / 4)) : |Δ_[k]^[3] f x| ≤ 4 * F * ‖k‖ ^ α := by
    rw [mem_ball_zero_iff] at hx
    have hj (j : ℕ) (hj : j ≤ 2) : ‖x + j • k‖ < 3 / 4 + 2 * ‖k‖ := by
      have : ‖j • k‖ ≤ 2 * ‖k‖ := norm_nsmul_le.trans (by gcongr; exact_mod_cast hj)
      linarith [norm_add_le x (j • k)]
    rw [Function.iterate_succ_apply]
    refine (PDEResLib.abs_fwdDiff_iter_le k 2 (B := F * ‖k‖ ^ α) fun j hj' ↦ ?_).trans_eq (by ring)
    simpa [fwdDiff] using hfF (x + j • k + k)
      (mem_ball_zero_iff.2 (by linarith [hj j hj', norm_add_le (x + j • k) k])) (x + j • k)
      (mem_ball_zero_iff.2 (by linarith [hj j hj', norm_nonneg k]))
  exact ⟨IsNonlocalPucciSub.mono h3.1 subset_rfl fun x hx ↦ (abs_le.1 (hb x hx)).1,
    IsNonlocalPucciSuper.mono ⟨h3.2.1, h3.2.2.1, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ by
      rw [nonlocalPucciMinus_eq_nonlocalPucciPlus]
      exact h3.2.2.2 x hx N hN hxN hNΩ φ hφ hM hφx hle⟩ subset_rfl
      fun x hx ↦ (abs_le.1 (hb x hx)).2⟩

end EllipticRegularity

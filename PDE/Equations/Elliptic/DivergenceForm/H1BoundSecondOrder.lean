import PDE.Equations.Elliptic.DivergenceForm.PoincareEnergyEstimates

/-!
# The `H¹` a priori bound `‖u‖_{H¹} ≤ C ‖f‖_{L²}` for divergence-form Dirichlet problems

For a second-order-only, bounded, uniformly elliptic (`θ`) operator on a domain with Poincaré
constant `C_P`, the weak solution `u ∈ H¹₀(U)` of `Lu = f`, `u = 0` on `∂U`, satisfies

  `‖u‖_{H¹(U)} ≤ ((1 + C_P)/θ) ‖f‖_{L²(U)}`   (`norm_le_of_isWeakSolution`).

This is the explicit coercivity bound `B(v,v) ≥ (θ/(1 + C_P)) ‖v‖²_{H¹}` (`bilinCLM_coercive_bound`,
the quantitative content of `bilinCLM_isCoercive`) combined with the abstract Lax–Milgram bound
`‖u‖ ≤ ‖F‖/β` and `‖F‖_{H⁻¹} ≤ ‖f‖_{L²}` for `F = (f, ·)_{L²}` (`norm_L2ToHinvCLM_le`).
-/

open MeasureTheory Filter ParabolicCoeffs

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- **Explicit coercivity bound**: `(θ/(1 + C_P)) ‖u‖² ≤ B(u,u)` for a second-order-only,
uniformly elliptic form on a domain with Poincaré constant `C_P`. -/
theorem bilinCLM_coercive_bound (P : ParabolicCoeffs d) {M θ Cp : ℝ}
    (hM : P.IsBounded M) (h2 : IsSecondOrderOnly P)
    (hP_ell : P.IsUniformlyParabolic U θ) (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
    (u : H1U0 d U hU) :
    θ / (1 + Cp) * ‖u‖ ^ 2 ≤ bilinCLM (hU := hU) P hM u u := by
  have hθ : 0 < θ := hP_ell.1
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hpu : ∀ i, MemLp (partialU i u) 2 (μU d U) := fun i =>
    WkpU.weakDeriv_memLp u.val 1 (le_refl 1) (fun _ => i)
  set T := ∑ i : Fin d, ‖(hpu i).toLp (partialU i u)‖ ^ 2 with hT
  have hgrad : θ * T ≤ bilinCLM (hU := hU) P hM u u := by
    have h := parabilinform_principal_lower P hP_ell hM.1 u
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (norm_toLp_sq (partialU i u) (hpu i)).symm)] at h
    rw [bilinCLM_apply, parabilinform_of_secondOrderOnly P h2 u u]
    exact h
  have hsplit : ‖u‖ ^ 2 = ‖WkpU.toLp u.val‖ ^ 2 + T := by
    rw [H1_norm_sq_split u,
        sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2)]
    exact congrArg (‖WkpU.toLp u.val‖ ^ 2 + ·) (Finset.sum_congr rfl (fun i _ => rfl))
  have hPoin : ‖WkpU.toLp u.val‖ ^ 2 ≤ Cp * T := by
    have h := hPoincare u
    rw [sum_funUnique_fin (fun s => ‖WkpU.derivtoLp u.val 1 (le_refl 1) s‖ ^ 2)] at h
    exact h.trans (le_of_eq (congrArg (Cp * ·) (Finset.sum_congr rfl (fun i _ => rfl))))
  have hkey : ‖u‖ ^ 2 ≤ (1 + Cp) * T := by rw [hsplit]; linarith
  calc θ / (1 + Cp) * ‖u‖ ^ 2
      ≤ θ / (1 + Cp) * ((1 + Cp) * T) :=
        mul_le_mul_of_nonneg_left hkey (div_nonneg hθ.le h1Cp.le)
    _ = θ * T := by field_simp
    _ ≤ bilinCLM (hU := hU) P hM u u := hgrad

/-- `‖(f, ·)_{L²}‖_{H⁻¹(U)} ≤ ‖f‖_{L²(U)}`. -/
theorem norm_L2ToHinvCLM_le (f : Lp ℝ 2 (μU d U)) :
    ‖(L2ToHinvCLM f : H1U0_dual d U hU)‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v => by
    rw [L2ToHinvCLM_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (H1U0.l2_norm_le_norm v) (norm_nonneg _))

/-- **`H¹` a priori bound** `‖u‖_{H¹(U)} ≤ ((1 + C_P)/θ) ‖f‖_{L²(U)}` for the weak solution of
`Lu = f`, `u = 0` on `∂U` (second-order-only, bounded, uniformly elliptic `L`; `C_P` the
Poincaré constant of `U`). -/
theorem norm_le_of_isWeakSolution (P : ParabolicCoeffs d) {M θ Cp : ℝ}
    (hM : P.IsBounded M) (h2 : IsSecondOrderOnly P)
    (hP_ell : P.IsUniformlyParabolic U θ) (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
    {f : Lp ℝ 2 (μU d U)} {u : H1U0 d U hU} (hu : IsWeakSolution P f u) :
    ‖u‖ ≤ (1 + Cp) / θ * ‖f‖ := by
  have hθ : 0 < θ := hP_ell.1
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hβ : 0 < θ / (1 + Cp) := div_pos hθ h1Cp
  have h := norm_le_div_of_isCoercive (bilinCLM (hU := hU) P hM) hβ
    (fun v => bilinCLM_coercive_bound P hM h2 hP_ell hCp hPoincare v) (L2ToHinvCLM f)
    (fun v => hu v)
  calc ‖u‖ ≤ ‖(L2ToHinvCLM f : H1U0_dual d U hU)‖ / (θ / (1 + Cp)) := h
    _ ≤ ‖f‖ / (θ / (1 + Cp)) := div_le_div_of_nonneg_right (norm_L2ToHinvCLM_le f) hβ.le
    _ = (1 + Cp) / θ * ‖f‖ := by field_simp

end Elliptic

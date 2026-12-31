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
  classical
  have hT := isTranslationInvariant_nonlocalPucciPlus (d := d) σ lam lam
  have hI := isNonlocalElliptic_nonlocalPucciPlus (d := d) hd hσ0 hσ hl le_rfl Ω'
  obtain ⟨h1, h2⟩ := isNonlocalViscSol_iff.1 hu
  have t1 := h1.comp_add hσ0.le hT h hΩ
  have t2 := h2.comp_add hσ0.le hT h hΩ
  have r1 := h1.comp_add hσ0.le hT 0 (Ω' := Ω') (fun x hx ↦ by simpa using hsub hx)
  have r2 := h2.comp_add hσ0.le hT 0 (Ω' := Ω') (fun x hx ↦ by simpa using hsub hx)
  simp only [add_zero] at r1 r2
  have c1 : ContinuousOn (fun x ↦ f (x + h)) Ω' := hf.comp (by fun_prop) hΩ
  have c2 : ContinuousOn f Ω' := hf.mono hsub
  have s1 := t1.sub_isNonlocalLowerSuper hd hσ0 hσ hl le_rfl hI hT hΩ' c1 c2 r2
  have s2 := (r1.sub_isNonlocalLowerSuper hd hσ0 hσ hl le_rfl hI hT hΩ' c2 c1 t2).neg
  refine isNonlocalViscSol_iff.2 ⟨s1, ?_⟩
  have e : (fun (v : E → ℝ) x ↦ -nonlocalPucciPlus σ lam lam (fun y ↦ -v y) x) =
      nonlocalPucciPlus σ lam lam := by
    funext v x
    rw [nonlocalPucciPlus_neg, neg_neg, nonlocalPucciMinus_eq_nonlocalPucciPlus]
  simp only [neg_sub] at s2
  rwa [e] at s2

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
  have h1 := key σ hσ₀σ hσ α (σ + α) A (4 * F) u (by linarith) (by linarith) le_rfl hA
    (by positivity) huA (fun k hk ↦ ?_) h (by exact_mod_cast hh) x hx
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ C * A := by positivity
    linarith
  have hk' : 3 * ‖k‖ ≤ 1 / 4 := by exact_mod_cast hk
  have hfc : ContinuousOn f (ball 0 1) := by
    intro x hx
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hfF y hy x hx) ?_)
    have h2 : Continuous fun y : E ↦ F * ‖y - x‖ ^ α :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
        fun _ ↦ .inr hα.le)
    simpa [Real.zero_rpow hα.ne'] using (h2.tendsto x).mono_left nhdsWithin_le_nhds
  have hsub : ball (0 : E) (3 / 4 + (3 : ℕ) * ‖k‖) ⊆ ball 0 1 :=
    ball_subset_ball (by push_cast; linarith)
  obtain ⟨-, h3⟩ := IsNonlocalViscSol.fwdDiff_iter_of_eq hd hσ0 hσ hl.le 3 (hfc.mono hsub)
    ⟨⟨hu.1.1, hu.1.2.1.mono hsub, fun x hx N hN hxN hNΩ ↦
      hu.1.2.2 x (hsub hx) N hN hxN (hNΩ.trans hsub)⟩, hu.2.1, hu.2.2.1.mono hsub,
      fun x hx N hN hxN hNΩ ↦ hu.2.2.2 x (hsub hx) N hN hxN (hNΩ.trans hsub)⟩
  have hb : ∀ x ∈ ball (0 : E) (3 / 4), |Δ_[k]^[3] f x| ≤ 4 * F * ‖k‖ ^ α := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    have m0 : x ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (by linarith)
    have m1 : x + k ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (by
      linarith [norm_add_le x k, norm_nonneg k])
    have m2 : x + k + k ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (by
      linarith [norm_add_le x k, norm_add_le (x + k) k, norm_nonneg k])
    have m3 : x + k + k + k ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (by
      linarith [norm_add_le x k, norm_add_le (x + k) k, norm_add_le (x + k + k) k])
    have h4 := hfF _ m1 _ m0
    have h5 := hfF _ m2 _ m1
    have h6 := hfF _ m3 _ m2
    rw [add_sub_cancel_left] at h4 h5 h6
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff]
    rw [abs_le] at h4 h5 h6 ⊢
    constructor <;> linarith
  exact ⟨IsNonlocalPucciSub.mono h3.1 subset_rfl fun x hx ↦ (abs_le.1 (hb x hx)).1,
    IsNonlocalPucciSuper.mono ⟨h3.2.1, h3.2.2.1, fun x hx N hN hxN hNΩ φ hφ hM hφx hle ↦ by
      rw [nonlocalPucciMinus_eq_nonlocalPucciPlus]
      exact h3.2.2.2 x hx N hN hxN hNΩ φ hφ hM hφx hle⟩ subset_rfl
      fun x hx ↦ (abs_le.1 (hb x hx)).2⟩

end EllipticRegularity

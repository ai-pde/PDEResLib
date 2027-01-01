import PDEResLib.EllipticRegularity.Nonlocal.Schauder.LinearEstimate
import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Difference
import PDEResLib.Toolkit.FunctionSpaces.Holder.HigherDifferences

/-!
# `C^{1,β}` regularity for fully nonlinear translation invariant equations

Viscosity solutions of `I u = f` in `B_1`, for translation invariant elliptic operators `I` of order
`σ` such as the operators of Bellman and Isaacs type with kernels `K_{ij}(y)`. No regularity of the
kernels is assumed. If `u` is Hölder continuous on `ℝᵈ` with the exponent `α` and `f` is Hölder
continuous with the exponent `α`, then `u` is almost of class `C^{σ+α}` or almost Lipschitz,
whichever is less, and of class `C^{1,β}` if `σ + α > 1`.

## Main results

* `IsNonlocalViscSol.isNonlocalPucci_fwdDiff`: the increments satisfy the extremal inequalities.
* `exists_abs_sub_le_rpow_of_isNonlocalViscSol`: Hölder regularity of every order `τ < 1`,
  `τ ≤ σ + α`.
* `exists_abs_fwdDiff_two_le_of_isNonlocalViscSol`: second differences of order `1 + β`.
* `exists_fderiv_holder_of_isNonlocalViscSol`: `C^{1,β}` regularity.

## References

* D. Kriventsov, *C^{1,α} interior regularity for nonlinear nonlocal elliptic equations with rough
  kernels*, Comm. Partial Differential Equations 38 (2013).
* J. Serra, *Regularity for fully nonlinear nonlocal parabolic equations with rough kernels*, Calc.
  Var. Partial Differential Equations 54 (2015).
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam α : ℝ} {I : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
  {f u : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

open Classical in
/-- **Translations of subsolutions**: the translate by `a` is a subsolution for the translated
operator `v ↦ I (v(· − a))(· + a)`. -/
theorem IsNonlocalUpperSub.comp_add_shift (hσ : 0 ≤ σ) (hu : IsNonlocalUpperSub σ I f Ω u) (a : E)
    {Ω' : Set E} (hΩ : ∀ x ∈ Ω', x + a ∈ Ω) :
    IsNonlocalUpperSub σ (fun v x ↦ I (fun y ↦ v (y - a)) (x + a)) (fun x ↦ f (x + a)) Ω'
      fun x ↦ u (x + a) := by
  refine ⟨hu.1.comp_add hσ a, fun x hx c hc ↦ ?_, fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hφu ↦ ?_⟩
  · have h1 : Filter.Tendsto (fun y : E ↦ y + a) (nhdsWithin x Ω') (nhdsWithin (x + a) Ω) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto x).mono_left
        nhdsWithin_le_nhds, Filter.eventually_of_mem self_mem_nhdsWithin hΩ⟩
    exact h1.eventually (hu.2.1 _ (hΩ x hx) c hc)
  · set N' : Set E := (fun y ↦ y - a) ⁻¹' N with hN'
    have hc : Continuous fun y : E ↦ y - a := by fun_prop
    have h1 := hu.2.2 (x + a) (hΩ x hx) N' (hN.preimage hc) (by simpa [hN'] using hxN)
      (fun y hy ↦ by simpa using hΩ _ (hNΩ hy)) (fun y ↦ φ (y - a))
      (hφ.comp (by fun_prop : ContDiff ℝ 2 fun y : E ↦ y - a).contDiffOn fun y hy ↦ hy)
      ⟨M, fun y hy ↦ hM _ hy⟩ (by simpa using hφx) fun y hy ↦ by simpa using hφu _ hy
    convert h1 using 2
    funext y
    by_cases hy : y - a ∈ N <;> simp [N', hy]

/-- **Translations of subsolutions**, for operators whose values at `v` and at its translate by `a`
differ by at most `b`. -/
theorem IsNonlocalUpperSub.comp_add_of_abs_sub_le (hσ : 0 < σ) {a : E} {b : ℝ} {Ω' : Set E}
    (hT : ∀ x ∈ Ω', ∀ v : E → ℝ, IsNonlocalAdmissible σ v (x + a) →
      |I (fun y ↦ v (y + a)) x - I v (x + a)| ≤ b)
    (hu : IsNonlocalUpperSub σ I f Ω u) (hΩ : ∀ x ∈ Ω', x + a ∈ Ω) :
    IsNonlocalUpperSub σ I (fun x ↦ f (x + a) - b) Ω' fun x ↦ u (x + a) := by
  classical
  have h1 := hu.comp_add_shift hσ.le a hΩ
  refine ⟨h1.1, h1.2.1, fun x hx N hN hxN hNΩ φ hφ hM hφx hφu ↦ ?_⟩
  have h2 := h1.2.2 x hx N hN hxN hNΩ φ hφ hM hφx hφu
  have h3 := isNonlocalAdmissible_piecewise hσ h1.1 hN hxN hφ hM
  have h5 : IsNonlocalAdmissible σ
      (fun y ↦ N.piecewise φ (fun x ↦ u (x + a)) (y - a)) (x + a) := by
    have := IsNonlocalAdmissible.comp_add (a := -a) (x := x + a) hσ.le
      (by rwa [add_neg_cancel_right])
    convert this using 2 with y
    exact congrArg (N.piecewise φ fun x ↦ u (x + a) : E → ℝ) (sub_eq_add_neg y a)
  have h4 := hT x hx _ h5
  have e1 : (fun y ↦ N.piecewise φ (fun x ↦ u (x + a)) (y + a - a)) =
      N.piecewise φ fun x ↦ u (x + a) := by
    funext y
    rw [add_sub_cancel_right]
  rw [e1] at h4
  linarith [(abs_le.1 h4).1]

/-- **Translations of supersolutions**, for operators whose values at `v` and at its translate by
`a` differ by at most `b`. -/
theorem IsNonlocalLowerSuper.comp_add_of_abs_sub_le (hσ : 0 < σ) {a : E} {b : ℝ} {Ω' : Set E}
    (hT : ∀ x ∈ Ω', ∀ v : E → ℝ, IsNonlocalAdmissible σ v (x + a) →
      |I (fun y ↦ v (y + a)) x - I v (x + a)| ≤ b)
    (hu : IsNonlocalLowerSuper σ I f Ω u) (hΩ : ∀ x ∈ Ω', x + a ∈ Ω) :
    IsNonlocalLowerSuper σ I (fun x ↦ f (x + a) + b) Ω' fun x ↦ u (x + a) := by
  have h1 := (hu.neg.comp_add_of_abs_sub_le hσ (b := b) (fun x hx v hv ↦ by
    have := hT x hx (fun y ↦ -v y) hv.neg
    rwa [neg_sub_neg, abs_sub_comm]) hΩ).neg
  simpa [add_comm] using h1

/-- **Translations of subsolutions** of translation invariant equations. -/
theorem IsNonlocalUpperSub.comp_add (hσ : 0 ≤ σ) (hT : IsTranslationInvariant I)
    (hu : IsNonlocalUpperSub σ I f Ω u) (a : E) {Ω' : Set E} (hΩ : ∀ x ∈ Ω', x + a ∈ Ω) :
    IsNonlocalUpperSub σ I (fun x ↦ f (x + a)) Ω' fun x ↦ u (x + a) := by
  have h1 := hu.comp_add_shift hσ a hΩ
  have h2 : (fun v x ↦ I (fun y ↦ v (y - a)) (x + a)) = I := by
    funext v x
    rw [← hT]
    congr 1
    funext y
    rw [add_sub_cancel_right]
  rwa [h2] at h1

/-- **Translations of supersolutions** of translation invariant equations. -/
theorem IsNonlocalLowerSuper.comp_add (hσ : 0 ≤ σ) (hT : IsTranslationInvariant I)
    (hu : IsNonlocalLowerSuper σ I f Ω u) (a : E) {Ω' : Set E} (hΩ : ∀ x ∈ Ω', x + a ∈ Ω) :
    IsNonlocalLowerSuper σ I (fun x ↦ f (x + a)) Ω' fun x ↦ u (x + a) := by
  have h1 := (hu.neg.comp_add hσ hT.neg a hΩ).neg
  simpa using h1

/-- **The increments of solutions satisfy the extremal inequalities** in every open set `Ω'` with
`Ω', Ω' + h ⊆ Ω`. -/
theorem IsNonlocalViscSol.isNonlocalPucci_fwdDiff (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (hT : IsTranslationInvariant I) (hf : ContinuousOn f Ω) (hu : IsNonlocalViscSol σ I f Ω u)
    {h : E} {Ω' : Set E} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (hΩ : ∀ x ∈ Ω', x + h ∈ Ω) {B : ℝ}
    (hB : ∀ x ∈ Ω', |f (x + h) - f x| ≤ B) :
    IsNonlocalPucciSub σ lam Lam (fun _ ↦ -B) Ω' (Δ_[h] u) ∧
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ B) Ω' (Δ_[h] u) := by
  classical
  obtain ⟨h1, h2⟩ := isNonlocalViscSol_iff.1 hu
  have t1 := h1.comp_add hσ0.le hT h hΩ
  have t2 := h2.comp_add hσ0.le hT h hΩ
  have r1 := h1.comp_add hσ0.le hT 0 (Ω' := Ω') (fun x hx ↦ by simpa using hsub hx)
  have r2 := h2.comp_add hσ0.le hT 0 (Ω' := Ω') (fun x hx ↦ by simpa using hsub hx)
  simp only [add_zero] at r1 r2
  have c1 : ContinuousOn (fun x ↦ f (x + h)) Ω' := hf.comp (by fun_prop) hΩ
  have c2 : ContinuousOn f Ω' := hf.mono hsub
  have huc : ContinuousOn (Δ_[h] u) Ω' :=
    (hu.1.2.1.comp (by fun_prop) hΩ).sub (hu.1.2.1.mono hsub)
  have s1 := t1.sub_isNonlocalLowerSuper hd hσ0 hσ hl hlL (hI.mono hsub) hT hΩ' c1 c2 r2
  have s2 := r1.sub_isNonlocalLowerSuper hd hσ0 hσ hl hlL (hI.mono hsub) hT hΩ' c2 c1 t2
  have p1 : IsNonlocalPucciSub σ lam Lam (fun x ↦ f (x + h) - f x) Ω' (Δ_[h] u) :=
    ⟨s1.1, huc, s1.2.2⟩
  have p2 : IsNonlocalPucciSub σ lam Lam (fun x ↦ f x - f (x + h)) Ω' (fun x ↦ -Δ_[h] u x) := by
    have e : (fun x ↦ -Δ_[h] u x) = fun x ↦ u x - u (x + h) := by
      funext x
      simp only [fwdDiff, neg_sub]
    rw [e]
    exact ⟨s2.1, by rw [← e]; exact huc.neg, s2.2.2⟩
  refine ⟨p1.mono subset_rfl fun x hx ↦ (abs_le.1 (hB x hx)).1, ?_⟩
  have p3 := p2.neg
  simp only [neg_neg, neg_sub] at p3
  exact p3.mono subset_rfl fun x hx ↦ (abs_le.1 (hB x hx)).2

/-- **Hölder regularity of every order below one** for fully nonlinear translation invariant
equations: if `|u(x) − u(y)| ≤ A |x − y|^α` on `ℝᵈ` and `f` has the Hölder constant `F` in `B_1`,
then `|u(x + h) − u(x)| ≤ C (A + F) ‖h‖^τ` in `B_{1/2}`, for `τ ≤ σ + α`, `τ ≤ τ₀ < 1`. The constant
is uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_abs_sub_le_rpow_of_isNonlocalViscSol (hd : 0 < d) {σ₀ τ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) (hτ₀ : τ₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (α τ A F : ℝ) (I : (E → ℝ) → E → ℝ)
      (f u : E → ℝ), 0 ≤ τ → τ ≤ τ₀ → τ ≤ σ + α → 0 ≤ A → 0 ≤ F →
      IsNonlocalElliptic σ lam Lam (ball 0 1) I → IsTranslationInvariant I →
      ContinuousOn f (ball 0 1) → IsNonlocalViscSol σ I f (ball 0 1) u →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      ∀ h : E, ‖h‖ < 1 / 4 → ∀ x ∈ ball (0 : E) (1 / 2),
        |u (x + h) - u x| ≤ C * (A + F) * ‖h‖ ^ τ := by
  obtain ⟨C, hC, key⟩ := exists_abs_fwdDiff_iter_le_rpow (d := d) (τ₀ := τ₀) hd hl hlL hσ₀
    one_ne_zero (by simpa using hτ₀)
  refine ⟨C, hC, fun σ hσ0 hσ α τ A F I f u hτ hττ hτσ hA hF hI hT hfc hu huA hf h hh x hx ↦ ?_⟩
  have h1 := key σ hσ0 hσ α τ A F u hτ hττ hτσ hA hF huA (fun k hk ↦ ?_) h (by simpa using hh) x hx
  · simpa [fwdDiff] using h1
  · have hk' : ‖k‖ ≤ 1 / 4 := by simpa using hk
    have hs : ball (0 : E) (3 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
    have hm : ∀ x ∈ ball (0 : E) (3 / 4), x + k ∈ ball (0 : E) 1 := fun x hx ↦ by
      rw [mem_ball_zero_iff] at hx ⊢
      linarith [norm_add_le x k]
    rw [Function.iterate_one]
    exact hu.isNonlocalPucci_fwdDiff hd (hσ₀.trans_le hσ0) hσ hl.le hlL hI hT hfc isOpen_ball hs hm
      fun x hx ↦ by simpa using hf _ (hm x hx) _ (hs hx)

/-- **Second differences of order `1 + β`** for fully nonlinear translation invariant equations, if
`σ₀ + α > 1`. The exponent `β` and the constant are uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_abs_fwdDiff_two_le_of_isNonlocalViscSol (hd : 0 < d) {σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) (hα : 0 ≤ α) (hα1 : α < 1) (hσα : 1 < σ₀ + α) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (A F : ℝ)
      (I : (E → ℝ) → E → ℝ) (f u : E → ℝ), 0 ≤ A → 0 ≤ F →
      IsNonlocalElliptic σ lam Lam (ball 0 1) I → IsTranslationInvariant I →
      ContinuousOn f (ball 0 1) → IsNonlocalViscSol σ I f (ball 0 1) u →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      ∀ h : E, ‖h‖ < 1 / 4 → ∀ x ∈ ball (0 : E) (1 / 4),
        |Δ_[h]^[2] u x| ≤ C * (A + F) * ‖h‖ ^ (1 + β) := by
  obtain ⟨β₀, C₀, hβ₀, hC₀, hol⟩ := exists_holder_isNonlocalPucci_near_far (d := d) hd hl hlL hσ₀
  set b := min β₀ 1 with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := min_le_right _ _
  -- the exponent of the radius
  set θ := (1 - α) / σ₀ with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) hσ₀
  have hθ1 : θ < 1 := (div_lt_one hσ₀).2 (by linarith)
  set δ := (1 - θ) * b / 2 with hδ
  have hθ2 : 0 < 1 - θ := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ]; nlinarith
  obtain ⟨C₁, hC₁, lip⟩ := exists_abs_sub_le_rpow_of_isNonlocalViscSol (d := d) (τ₀ := 1 - δ) hd hl
    hlL hσ₀ (by linarith)
  set t₁ : ℝ := (1 / 32) ^ (1 - θ)⁻¹ with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  refine ⟨δ, 2 * t₁⁻¹ ^ 2 + 16 * C₀ * (C₁ + 64), hδ0, by linarith, by positivity,
    fun σ hσ0 hσ A F I f u hA hF hI hT hfc hu huA hf h hh x hx ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  set M := A + F with hM
  have hM0 : 0 ≤ M := by positivity
  have hAM : A ≤ M := le_add_of_nonneg_right hF
  have hFM : F ≤ M := le_add_of_nonneg_left hA
  rcases eq_or_ne h 0 with rfl | h0
  · have : Δ_[(0 : E)]^[2] u x = 0 := by
      rw [fwdDiff_iter_succ_apply, add_zero, sub_self]
    rw [this, abs_zero]
    positivity
  have hh0 := norm_pos_iff.2 h0
  have hh1 : ‖h‖ ≤ 1 := by linarith
  have hG : ∀ y, |Δ_[h] u y| ≤ A * ‖h‖ ^ α := fun y ↦ by simpa [fwdDiff] using huA (y + h) y
  rcases le_or_gt t₁ ‖h‖ with hlarge | hsmall
  · -- large steps
    have h1 : 1 ≤ t₁⁻¹ * ‖h‖ := by rw [inv_mul_eq_div, one_le_div ht₁0]; exact hlarge
    have h2 : ‖h‖ ^ α ≤ t₁⁻¹ ^ 2 * ‖h‖ ^ (1 + δ) := by
      calc ‖h‖ ^ α ≤ (t₁⁻¹ * ‖h‖) ^ 2 * ‖h‖ ^ α :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)
        _ = t₁⁻¹ ^ 2 * ‖h‖ ^ (2 + α) := by
            rw [mul_pow, Real.rpow_add hh0, Real.rpow_two]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by linarith)
    have h3 : 0 ≤ 16 * C₀ * (C₁ + 64) * M * ‖h‖ ^ (1 + δ) := by positivity
    calc _ ≤ 2 ^ 1 * (A * ‖h‖ ^ α) := abs_fwdDiff_iter_succ_le_of_holder huA h 1 x
      _ ≤ 2 ^ 1 * (M * (t₁⁻¹ ^ 2 * ‖h‖ ^ (1 + δ))) := by gcongr
      _ = 2 * t₁⁻¹ ^ 2 * M * ‖h‖ ^ (1 + δ) := by ring
      _ ≤ _ := by linarith
  · -- small steps
    have hx' : ‖x‖ < 1 / 4 := by simpa using hx
    set ρ := ‖h‖ ^ θ / 16 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hhθ : ‖h‖ ^ θ ≤ 1 := Real.rpow_le_one hh0.le hh1 hθ0.le
    have hsplit : ‖h‖ = ‖h‖ ^ (1 - θ) * ‖h‖ ^ θ := by
      rw [← Real.rpow_add hh0, sub_add_cancel, Real.rpow_one]
    have h32 : ‖h‖ ^ (1 - θ) < 1 / 32 := by
      have h1 := Real.rpow_lt_rpow hh0.le hsmall (by linarith : 0 < 1 - θ)
      rwa [ht₁, ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by linarith), Real.rpow_one] at h1
    have hhρ : ‖h‖ < ρ / 2 := by
      have hθp : 0 < ‖h‖ ^ θ := by positivity
      rw [hρ]
      nlinarith
    have hsub : ∀ s : ℝ, s ≤ 1 / 4 → ball x s ⊆ ball 0 (1 / 2) := fun s hs y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le y x]
    have hs1 : ball (0 : E) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
    have hm : ∀ y ∈ ball x (1 / 8 / 2), y + h ∈ ball (0 : E) 1 := fun y hy ↦ by
      have := hsub _ (by norm_num) hy
      rw [mem_ball_zero_iff] at this ⊢
      linarith [norm_add_le y h]
    obtain ⟨p1, p2⟩ := hu.isNonlocalPucci_fwdDiff hd hσ' hσ hl.le hlL hI hT hfc
      (Ω' := ball x (1 / 8 / 2)) isOpen_ball ((hsub _ (by norm_num)).trans hs1) hm
      (B := F * ‖h‖ ^ α) fun y hy ↦ by
        simpa using hf _ (hm y hy) _ (hs1 (hsub _ (by norm_num) hy))
    have h1 := hol σ hσ0 hσ (F * ‖h‖ ^ α) (C₁ * M * ‖h‖ ^ (1 - δ)) (A * ‖h‖ ^ α) (1 / 8) ρ (Δ_[h]
      u) x
      (by positivity) (by positivity) hρ0 (by rw [hρ]; linarith) p1 p2
      (fun y hy ↦ lip σ hσ0 hσ α (1 - δ) A F I f u (by linarith) le_rfl (by linarith) hA hF hI hT
        hfc
        hu huA hf h hh y (hsub _ (by norm_num) hy)) hG (x + h)
      (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]) x (mem_ball_self (by positivity))
    rw [dist_eq_norm, add_sub_cancel_left] at h1
    have hq : ‖h‖ / ρ = 16 * ‖h‖ ^ (1 - θ) := by
      have hθp : 0 < ‖h‖ ^ θ := by positivity
      rw [hρ, div_eq_iff (by positivity)]
      calc ‖h‖ = ‖h‖ ^ (1 - θ) * ‖h‖ ^ θ := hsplit
        _ = _ := by ring
    have h2 : (‖h‖ / ρ) ^ β₀ ≤ 16 * ‖h‖ ^ (2 * δ) := by
      have hq0 : 0 < ‖h‖ / ρ := by positivity
      calc (‖h‖ / ρ) ^ β₀ ≤ (‖h‖ / ρ) ^ b :=
            Real.rpow_le_rpow_of_exponent_ge hq0 (by rw [hq]; linarith) (min_le_left _ _)
        _ = 16 ^ b * ‖h‖ ^ (2 * δ) := by
            rw [hq, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hh0.le]
            congr 2
            rw [hδ]; ring
        _ ≤ 16 * ‖h‖ ^ (2 * δ) := by
            gcongr
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hb1
    have h3 : ρ ^ σ * ‖h‖ ^ α ≤ ‖h‖ ^ (1 - δ) := by
      calc ρ ^ σ * ‖h‖ ^ α ≤ (‖h‖ ^ θ) ^ σ * ‖h‖ ^ α := by
            gcongr
            rw [hρ]
            linarith [(by positivity : 0 < ‖h‖ ^ θ)]
        _ = ‖h‖ ^ (θ * σ + α) := by rw [← Real.rpow_mul hh0.le, ← Real.rpow_add hh0]
        _ ≤ _ := by
            refine Real.rpow_le_rpow_of_exponent_ge hh0 hh1 ?_
            have : θ * σ₀ = 1 - α := div_mul_cancel₀ _ hσ₀.ne'
            nlinarith
    have h4 : (1 / 8 : ℝ) ^ (-σ) ≤ 64 := by
      calc (1 / 8 : ℝ) ^ (-σ) ≤ (1 / 8) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 64 := by rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
    have h5 : C₁ * M * ‖h‖ ^ (1 - δ) + ρ ^ σ * (F * ‖h‖ ^ α + A * ‖h‖ ^ α * (1 / 8) ^ (-σ)) ≤
        (C₁ + 64) * M * ‖h‖ ^ (1 - δ) := by
      have h6 : F + A * (1 / 8) ^ (-σ) ≤ 64 * M := by
        have := mul_le_mul_of_nonneg_left h4 hA
        rw [hM]
        linarith
      calc _ = C₁ * M * ‖h‖ ^ (1 - δ) + (F + A * (1 / 8) ^ (-σ)) * (ρ ^ σ * ‖h‖ ^ α) := by ring
        _ ≤ C₁ * M * ‖h‖ ^ (1 - δ) + 64 * M * ‖h‖ ^ (1 - δ) := by gcongr
        _ = _ := by ring
    have h7 : 0 ≤ 2 * t₁⁻¹ ^ 2 * M * ‖h‖ ^ (1 + δ) := by positivity
    calc |Δ_[h]^[2] u x| = |Δ_[h] u (x + h) - Δ_[h] u x| := by
          rw [fwdDiff_iter_succ_apply, Function.iterate_one]
      _ ≤ _ := h1
      _ ≤ C₀ * (16 * ‖h‖ ^ (2 * δ)) * ((C₁ + 64) * M * ‖h‖ ^ (1 - δ)) := by gcongr
      _ = 16 * C₀ * (C₁ + 64) * M * (‖h‖ ^ (2 * δ) * ‖h‖ ^ (1 - δ)) := by ring
      _ = 16 * C₀ * (C₁ + 64) * M * ‖h‖ ^ (1 + δ) := by
          rw [← Real.rpow_add hh0]
          congr 2
          ring
      _ ≤ _ := by linarith

/-- **`C^{1,β}` regularity for fully nonlinear translation invariant equations**, if
`σ₀ + α > 1`: a viscosity solution which is bounded by `A` and Hölder continuous on `ℝᵈ` is
differentiable near `0`, and its differential is bounded and Hölder continuous. The exponent and the
constant are uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_fderiv_holder_of_isNonlocalViscSol (hd : 0 < d) {σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) (hα : 0 ≤ α) (hα1 : α < 1) (hσα : 1 < σ₀ + α) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (A F : ℝ)
      (I : (E → ℝ) → E → ℝ) (f u : E → ℝ), 0 ≤ F →
      IsNonlocalElliptic σ lam Lam (ball 0 1) I → IsTranslationInvariant I →
      ContinuousOn f (ball 0 1) → IsNonlocalViscSol σ I f (ball 0 1) u → (∀ x, |u x| ≤ A) →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |f x - f y| ≤ F * ‖x - y‖ ^ α) →
      (∀ x ∈ ball (0 : E) (1 / 32), DifferentiableAt ℝ u x ∧ ‖fderiv ℝ u x‖ ≤ C * (A + F)) ∧
        ∀ x ∈ ball (0 : E) (1 / 32), ∀ y ∈ ball (0 : E) (1 / 32),
          ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C * (A + F) * ‖x - y‖ ^ β := by
  obtain ⟨β, C₁, hβ, hβ1, hC₁, h1⟩ := exists_abs_fwdDiff_two_le_of_isNonlocalViscSol (d := d) hd hl
    hlL hσ₀ hα hα1 hσα
  obtain ⟨C₂, hC₂, h2⟩ := @exists_hasFDerivAt_of_fwdDiff_two E _ _ _ (1 + β) (1 / 4)
    (by linarith) (by linarith) (by norm_num)
  refine ⟨β, C₂ * (1 + C₁), hβ, hβ1, by positivity,
    fun σ hσ0 hσ A F I f u hF hI hT hfc hu huA huh hf ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (huA 0)
  obtain ⟨e1, e2⟩ := h2 u 0 A (C₁ * (A + F)) hA (by positivity) (fun y _ ↦ huA y)
    (h1 σ hσ0 hσ A F I f u hA hF hI hT hfc hu huh hf)
  rw [div_div, show (4 : ℝ) * 8 = 32 by norm_num] at e1 e2
  refine ⟨fun x hx ↦ ⟨(e1 x hx).1, (e1 x hx).2.trans ?_⟩, fun x hx y hy ↦
    (e2 x hx y hy).trans ?_⟩
  · have : 0 ≤ C₂ * F := by positivity
    linarith
  · rw [add_sub_cancel_left]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ C₂ * (A + F) := by positivity
    linarith

end EllipticRegularity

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
  set V := N.piecewise φ fun x ↦ u (x + a)
  have h5 := IsNonlocalAdmissible.comp_add (a := -a) (x := x + a) hσ.le
    (by rwa [add_neg_cancel_right])
  simp only [← sub_eq_add_neg] at h5
  have h4 := hT x hx _ h5
  simp only [add_sub_cancel_right] at h4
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

/-- **The equation for the increments** of a solution and for their negatives. -/
theorem IsNonlocalViscSol.isNonlocalUpperSub_fwdDiff (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (hT : IsTranslationInvariant I) (hf : ContinuousOn f Ω) (hu : IsNonlocalViscSol σ I f Ω u)
    {h : E} {Ω' : Set E} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (hΩ : ∀ x ∈ Ω', x + h ∈ Ω) :
    IsNonlocalUpperSub σ (nonlocalPucciPlus σ lam Lam) (Δ_[h] f) Ω' (Δ_[h] u) ∧
      IsNonlocalUpperSub σ (nonlocalPucciPlus σ lam Lam) (fun x ↦ -Δ_[h] f x) Ω'
        fun x ↦ -Δ_[h] u x := by
  obtain ⟨h1, h2⟩ := isNonlocalViscSol_iff.1 hu
  have c1 : ContinuousOn (fun x ↦ f (x + h)) Ω' := hf.comp (by fun_prop) hΩ
  have c2 : ContinuousOn f Ω' := hf.mono hsub
  have s2 := (h1.mono hsub fun _ _ ↦ le_rfl).sub_isNonlocalLowerSuper hd hσ0 hσ hl hlL
    (hI.mono hsub) hT hΩ' c2 c1 (h2.comp_add hσ0.le hT h hΩ)
  refine ⟨(h1.comp_add hσ0.le hT h hΩ).sub_isNonlocalLowerSuper hd hσ0 hσ hl hlL (hI.mono hsub) hT
    hΩ' c1 c2 (h2.mono hsub fun _ _ ↦ le_rfl), ?_⟩
  simpa only [fwdDiff, neg_sub] using s2

/-- **The increments of solutions satisfy the extremal inequalities** in every open set `Ω'` with
`Ω', Ω' + h ⊆ Ω`. -/
theorem IsNonlocalViscSol.isNonlocalPucci_fwdDiff (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 ≤ lam) (hlL : lam ≤ Lam) (hI : IsNonlocalElliptic σ lam Lam Ω I)
    (hT : IsTranslationInvariant I) (hf : ContinuousOn f Ω) (hu : IsNonlocalViscSol σ I f Ω u)
    {h : E} {Ω' : Set E} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (hΩ : ∀ x ∈ Ω', x + h ∈ Ω) {B : ℝ}
    (hB : ∀ x ∈ Ω', |f (x + h) - f x| ≤ B) :
    IsNonlocalPucciSub σ lam Lam (fun _ ↦ -B) Ω' (Δ_[h] u) ∧
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ B) Ω' (Δ_[h] u) := by
  obtain ⟨s1, s2⟩ := hu.isNonlocalUpperSub_fwdDiff hd hσ0 hσ hl hlL hI hT hf hΩ' hsub hΩ
  have huc : ContinuousOn (Δ_[h] u) Ω' :=
    (hu.1.2.1.comp (by fun_prop) hΩ).sub (hu.1.2.1.mono hsub)
  have p1 : IsNonlocalPucciSub σ lam Lam (Δ_[h] f) Ω' (Δ_[h] u) := ⟨s1.1, huc, s1.2.2⟩
  have p2 := IsNonlocalPucciSub.neg (σ := σ) (lam := lam) (Lam := Lam) ⟨s2.1, huc.neg, s2.2.2⟩
  simp only [neg_neg] at p2
  exact ⟨p1.mono subset_rfl fun x hx ↦ (abs_le.1 (hB x hx)).1,
    p2.mono subset_rfl fun x hx ↦ (abs_le.1 (hB x hx)).2⟩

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

/-- Second differences of Hölder continuous functions for steps which are not small. -/
private theorem abs_fwdDiff_two_le_of_le {A t δ : ℝ} (hA : 0 ≤ A) (hα : 0 ≤ α) (hδ : δ ≤ 1)
    (huA : ∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) (ht : 0 < t) {h : E} (hh : t ≤ ‖h‖)
    (hh1 : ‖h‖ ≤ 1) (x : E) : |Δ_[h]^[2] u x| ≤ 2 * t⁻¹ ^ 2 * A * ‖h‖ ^ (1 + δ) := by
  have hh0 : 0 < ‖h‖ := ht.trans_le hh
  have h1 : 1 ≤ t⁻¹ * ‖h‖ := by rwa [inv_mul_eq_div, one_le_div ht]
  have h2 : ‖h‖ ^ (2 + α) ≤ ‖h‖ ^ (1 + δ) :=
    Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by linarith)
  calc _ ≤ 2 ^ 1 * (A * ‖h‖ ^ α) := abs_fwdDiff_iter_succ_le_of_holder huA h 1 x
    _ ≤ 2 ^ 1 * (A * ((t⁻¹ * ‖h‖) ^ 2 * ‖h‖ ^ α)) := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)
    _ = 2 * t⁻¹ ^ 2 * A * ‖h‖ ^ (2 + α) := by rw [Real.rpow_add hh0, Real.rpow_two]; ring
    _ ≤ _ := by gcongr

/-- The gain of the Hölder estimate on the ball of radius `t^θ / 16` for the step `t`. -/
private theorem div_radius_rpow_le {t θ β : ℝ} (ht : 0 < t) (ht1 : 16 * t ^ (1 - θ) ≤ 1) :
    (t / (t ^ θ / 16)) ^ β ≤ 16 * t ^ ((1 - θ) * min β 1) := by
  have hq : t / (t ^ θ / 16) = 16 * t ^ (1 - θ) := by
    rw [Real.rpow_sub ht, Real.rpow_one]
    field_simp
  rw [hq]
  calc _ ≤ (16 * t ^ (1 - θ)) ^ min β 1 :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) ht1 (min_le_left _ _)
    _ = 16 ^ min β 1 * t ^ ((1 - θ) * min β 1) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht.le]
    _ ≤ _ := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
          (min_le_right β 1)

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
  have hb0 : 0 < min β₀ 1 := by positivity
  -- the exponent of the radius
  set θ := (1 - α) / σ₀ with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) hσ₀
  have hθ1 : 0 < 1 - θ := sub_pos.2 ((div_lt_one hσ₀).2 (by linarith))
  obtain ⟨δ, hδ⟩ : ∃ δ, (1 - θ) * min β₀ 1 = 2 * δ := ⟨(1 - θ) * min β₀ 1 / 2, by ring⟩
  have hδ0 : 0 < δ := by linarith [mul_pos hθ1 hb0]
  have hδ1 : 2 * δ ≤ 1 := by
    rw [← hδ]
    exact (mul_le_of_le_one_right hθ1.le (min_le_right _ _)).trans (by linarith)
  obtain ⟨C₁, hC₁, lip⟩ := exists_abs_sub_le_rpow_of_isNonlocalViscSol (d := d) (τ₀ := 1 - δ) hd hl
    hlL hσ₀ (by linarith)
  set t₁ : ℝ := (1 / 32) ^ (1 - θ)⁻¹ with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  refine ⟨δ, 2 * t₁⁻¹ ^ 2 + 16 * C₀ * (C₁ + 64), hδ0, by linarith, by positivity,
    fun σ hσ0 hσ A F I f u hA hF hI hT hfc hu huA hf h hh x hx ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  rcases eq_or_ne h 0 with rfl | h0
  · rw [fwdDiff_iter_succ_apply, add_zero, sub_self, abs_zero]
    positivity
  have hh0 := norm_pos_iff.2 h0
  have hh1 : ‖h‖ ≤ 1 := by linarith
  rcases le_or_gt t₁ ‖h‖ with hlarge | hsmall
  · refine (abs_fwdDiff_two_le_of_le (δ := δ) hA hα (by linarith) huA ht₁0 hlarge hh1 x).trans ?_
    have h1 : 2 * t₁⁻¹ ^ 2 * A ≤ (2 * t₁⁻¹ ^ 2 + 16 * C₀ * (C₁ + 64)) * (A + F) :=
      mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hF) hA
        (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hx' : ‖x‖ < 1 / 4 := by simpa using hx
  have hθp : 0 < ‖h‖ ^ θ := by positivity
  have hhθ : ‖h‖ ^ θ ≤ 1 := Real.rpow_le_one hh0.le hh1 hθ0.le
  have h32 : ‖h‖ ^ (1 - θ) < 1 / 32 := by
    have h1 := Real.rpow_lt_rpow hh0.le hsmall hθ1
    rwa [ht₁, ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hθ1.ne', Real.rpow_one] at h1
  have hhρ : ‖h‖ < ‖h‖ ^ θ / 16 / 2 := by
    calc ‖h‖ = ‖h‖ ^ (1 - θ) * ‖h‖ ^ θ := by
          rw [← Real.rpow_add hh0, sub_add_cancel, Real.rpow_one]
      _ < 1 / 32 * ‖h‖ ^ θ := by gcongr
      _ = _ := by ring
  have hsub (s : ℝ) (hs : s ≤ 1 / 4) : ball x s ⊆ ball 0 (1 / 2) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hs1 : ball (0 : E) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hm (y : E) (hy : y ∈ ball x (1 / 8 / 2)) : y + h ∈ ball (0 : E) 1 := by
    have := hsub _ (by norm_num) hy
    rw [mem_ball_zero_iff] at this ⊢
    linarith [norm_add_le y h]
  obtain ⟨p1, p2⟩ := hu.isNonlocalPucci_fwdDiff hd hσ' hσ hl.le hlL hI hT hfc
    (Ω' := ball x (1 / 8 / 2)) isOpen_ball ((hsub _ (by norm_num)).trans hs1) hm
    (B := F * ‖h‖ ^ α) fun y hy ↦ by
      simpa using hf _ (hm y hy) _ (hs1 (hsub _ (by norm_num) hy))
  have h1 := hol σ hσ0 hσ _ (C₁ * (A + F) * ‖h‖ ^ (1 - δ)) (A * ‖h‖ ^ α) (1 / 8) (‖h‖ ^ θ / 16) _ x
    (by positivity) (by positivity) (by positivity) (by linarith) p1 p2
    (fun y hy ↦ lip σ hσ0 hσ α (1 - δ) A F I f u (by linarith) le_rfl (by linarith) hA hF hI hT
      hfc hu huA hf h hh y (hsub _ (by norm_num) hy))
    (fun y ↦ by simpa [fwdDiff] using huA (y + h) y) (x + h)
    (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]) x
    (mem_ball_self (by positivity))
  have h2 := div_radius_rpow_le (θ := θ) (β := β₀) hh0 (by linarith)
  rw [dist_eq_norm, add_sub_cancel_left] at h1
  rw [hδ] at h2
  have h3 : (‖h‖ ^ θ / 16) ^ σ * ‖h‖ ^ α ≤ ‖h‖ ^ (1 - δ) := by
    have h4 : 1 ≤ θ * σ + α := by
      linarith [mul_le_mul_of_nonneg_left hσ0 hθ0.le, div_mul_cancel₀ (1 - α) hσ₀.ne']
    calc _ ≤ (‖h‖ ^ θ) ^ σ * ‖h‖ ^ α := by gcongr; linarith
      _ = ‖h‖ ^ (θ * σ + α) := by rw [← Real.rpow_mul hh0.le, ← Real.rpow_add hh0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by linarith)
  have h6 : F + A * (1 / 8) ^ (-σ) ≤ 64 * (A + F) := by
    have h4 : (1 / 8 : ℝ) ^ (-σ) ≤ 64 := by
      calc (1 / 8 : ℝ) ^ (-σ) ≤ (1 / 8) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 64 := by rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
    linarith [mul_le_mul_of_nonneg_left h4 hA]
  rw [fwdDiff_iter_succ_apply, Function.iterate_one]
  calc _ ≤ _ := h1
    _ = C₀ * (‖h‖ / (‖h‖ ^ θ / 16)) ^ β₀ * (C₁ * (A + F) * ‖h‖ ^ (1 - δ) +
          (F + A * (1 / 8) ^ (-σ)) * ((‖h‖ ^ θ / 16) ^ σ * ‖h‖ ^ α)) := by ring
    _ ≤ C₀ * (16 * ‖h‖ ^ (2 * δ)) *
          (C₁ * (A + F) * ‖h‖ ^ (1 - δ) + 64 * (A + F) * ‖h‖ ^ (1 - δ)) := by gcongr
    _ = 16 * C₀ * (C₁ + 64) * (A + F) * ‖h‖ ^ (1 + δ) := by
        rw [show 1 + δ = 2 * δ + (1 - δ) by ring, Real.rpow_add hh0]
        ring
    _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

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
  have hle : C₂ * (A + C₁ * (A + F)) ≤ C₂ * (1 + C₁) * (A + F) := by
    linarith [mul_nonneg hC₂.le hF]
  rw [div_div, show (4 : ℝ) * 8 = 32 by norm_num] at e1 e2
  refine ⟨fun x hx ↦ ⟨(e1 x hx).1, (e1 x hx).2.trans hle⟩, fun x hx y hy ↦
    (e2 x hx y hy).trans ?_⟩
  rw [add_sub_cancel_left]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith [mul_nonneg hC₂.le hA, mul_nonneg hC₂.le hF]

end EllipticRegularity

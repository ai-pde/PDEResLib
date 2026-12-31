import PDEResLib.EllipticRegularity.Nonlocal.Schauder.LocalHolder
import PDEResLib.Toolkit.FunctionSpaces.Holder.FiniteDifferences
import PDEResLib.Toolkit.FunctionSpaces.Holder.SecondDifferences

/-!
# Decay of the differences of solutions

Let `u` be Hölder continuous on `ℝᵈ` with the exponent `α ≥ 0`. If the differences `Δ_h^m u` satisfy
the extremal inequalities in `B_{3/4}` with a right-hand side of size `‖h‖^α`, then
`|Δ_h^m u| ≤ C ‖h‖^τ` in `B_{1/2}` for `τ ≤ σ + α`, `τ < m`.
 This is the mechanism behind the nonlocal Schauder estimates: it applies to linear equations with
kernels without regularity in the jump variable (`m = 3`, `τ = σ + α`), and to fully nonlinear
translation invariant equations (`m = 1`). No regularity of `u` beyond the hypotheses is assumed,
and there is no approximation argument.

## Main results

* `exists_abs_fwdDiff_iter_le_rpow`: the decay of the differences.

## Proof
 The Hölder estimate for `Δ_h^m u` on a ball of radius `M ‖h‖` bounds `Δ_h^{m+1} u` by `ε sup |Δ_h^m
u| + C ‖h‖^{σ+α}`, with `ε` small if `M` is large; the values of `Δ_h^m u` far away are of size
`‖h‖^α` and contribute `(M ‖h‖)^σ ‖h‖^α`. Since `Δ_{2h}^m − 2^m Δ_h^m` is a combination of
differences of order `m + 1`, a bound for the step `2 h` passes to the step `h`. The bounds are
weighted by the square of the distance to the boundary.
-/

open MeasureTheory Metric Set PDEResLib
open scoped fwdDiff

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ}

/-- **Absorption**: a bounded function with `a ≤ θ S + b` whenever `a ≤ S`, `θ < 1`, satisfies
`a ≤ b / (1 − θ)`. -/
theorem le_div_of_forall_le_mul_add {X : Type*} {s : Set X} {a : X → ℝ} {θ b S₀ : ℝ} (hθ : θ < 1)
    (h0 : ∀ x ∈ s, a x ≤ S₀) (h : ∀ S, (∀ x ∈ s, a x ≤ S) → ∀ x ∈ s, a x ≤ θ * S + b) :
    ∀ x ∈ s, a x ≤ b / (1 - θ) := fun x hx ↦ by
  have hb : BddAbove (a '' s) := ⟨S₀, by rintro _ ⟨y, hy, rfl⟩; exact h0 y hy⟩
  have h1 : ∀ y ∈ s, a y ≤ sSup (a '' s) := fun y hy ↦ le_csSup hb (mem_image_of_mem a hy)
  have h2 : sSup (a '' s) ≤ θ * sSup (a '' s) + b :=
    csSup_le ⟨_, mem_image_of_mem a hx⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h _ h1 y hy)
  refine (h1 x hx).trans ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The weighted bound for the right-hand side of the Hölder estimate. -/
private theorem sq_mul_bound_le {σ α τ A F M g t S : ℝ} {m : ℕ} (hσ : σ < 2) (hA : 0 ≤ A)
    (hF : 0 ≤ F) (hg0 : 0 < g) (hg1 : g ≤ 1) (hM0 : 1 ≤ M) (ht0 : 0 < t)
    (hpow : t ^ σ * t ^ α ≤ t ^ τ) :
    g ^ 2 * (4 * S / g ^ 2 + (M * t) ^ σ * (F * t ^ α + 2 ^ m * A * t ^ α * (g / 2) ^ (-σ))) ≤
      4 * S + 4 * M ^ 2 * 2 ^ m * ((A + F) * t ^ τ) := by
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hD2 : g ^ 2 * (g / 2) ^ (-σ) ≤ 4 := by
    have h1 : (g / 2) ^ (-σ) ≤ (g / 2) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by linarith)
    have h2 : (g / 2) ^ (-2 : ℝ) = ((g / 2) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    calc g ^ 2 * (g / 2) ^ (-σ) ≤ g ^ 2 * ((g / 2) ^ 2)⁻¹ := by rw [← h2]; gcongr
      _ = 4 := by field_simp; norm_num
  have hMσ : M ^ σ ≤ M ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hM0 hσ.le
  have hg2 : g ^ 2 ≤ 1 := by nlinarith
  have e1 : g ^ 2 * (4 * S / g ^ 2 + (M * t) ^ σ *
      (F * t ^ α + 2 ^ m * A * t ^ α * (g / 2) ^ (-σ))) = 4 * S +
        M ^ σ * (g ^ 2 * F + 2 ^ m * A * (g ^ 2 * (g / 2) ^ (-σ))) * (t ^ σ * t ^ α) := by
    rw [Real.mul_rpow (by linarith) ht0.le, mul_add, mul_div_cancel₀ _ (by positivity)]
    ring
  have h1 : g ^ 2 * F ≤ 1 * F := by gcongr
  have h2 : 2 ^ m * A * (g ^ 2 * (g / 2) ^ (-σ)) ≤ 2 ^ m * A * 4 := by gcongr
  have h3 : 1 * F ≤ 2 ^ m * F := by gcongr
  have e2 : g ^ 2 * F + 2 ^ m * A * (g ^ 2 * (g / 2) ^ (-σ)) ≤ 4 * 2 ^ m * (A + F) := by
    have : 0 ≤ 2 ^ m * F := by positivity
    linarith
  have e3 : M ^ σ * (g ^ 2 * F + 2 ^ m * A * (g ^ 2 * (g / 2) ^ (-σ))) * (t ^ σ * t ^ α) ≤
      M ^ 2 * (4 * 2 ^ m * (A + F)) * t ^ τ := by gcongr
  rw [e1]
  linarith

/-- **One step of the iteration**: the bound for the difference with the step `h` in terms of the
difference with the step `2 h`, a small multiple of the weighted supremum `S` of the difference
itself, and the data. -/
private theorem weighted_step {β C₁ σ α τ A F M : ℝ} {m : ℕ} {u : E → ℝ} {h : E}
    (hC₁ : 0 < C₁) (hσ : σ < 2) (hτσ : τ ≤ σ + α)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hM : 2 * m + 1 ≤ M) (hh0 : 0 < ‖h‖) (hh1 : ‖h‖ ≤ 1)
    (hG : ∀ y, |Δ_[h]^[m] u y| ≤ 2 ^ m * A * ‖h‖ ^ α)
    (hol : ∀ (W D ρ : ℝ) (x : E), 0 < ρ → ρ ≤ D / 2 → ball x (D / 2) ⊆ ball 0 (3 / 4) →
      (∀ y ∈ ball x D, |Δ_[h]^[m] u y| ≤ W) → ∀ y ∈ ball x (ρ / 2), ∀ y' ∈ ball x (ρ / 2),
        |Δ_[h]^[m] u y - Δ_[h]^[m] u y'| ≤ C₁ * (dist y y' / ρ) ^ β *
          (W + ρ ^ σ * (F * ‖h‖ ^ α + 2 ^ m * A * ‖h‖ ^ α * D ^ (-σ))))
    (hε : C₁ * M⁻¹ ^ β * (m * 2 ^ m / 2) ≤ 1) {S : ℝ}
    (hS : ∀ x ∈ ball (0 : E) (3 / 4), (3 / 4 - ‖x‖) ^ 2 * |Δ_[h]^[m] u x| ≤ S) {x : E}
    (hx : x ∈ ball (0 : E) (3 / 4)) :
    2 ^ m * ((3 / 4 - ‖x‖) ^ 2 * |Δ_[h]^[m] u x|) ≤
      (3 / 4 - ‖x‖) ^ 2 * |Δ_[h + h]^[m] u x| + 4 * (C₁ * M⁻¹ ^ β * (m * 2 ^ m / 2)) * S +
        2 ^ m * (16 * M ^ 2 * 2 ^ m) * ((A + F) * ‖h‖ ^ τ) := by
  have hx' : ‖x‖ < 3 / 4 := by simpa using hx
  have hx0 := norm_nonneg x
  set g := 3 / 4 - ‖x‖ with hg
  have hg0 : 0 < g := by linarith
  have hg1 : g ≤ 3 / 4 := by linarith
  have hM0 : 1 ≤ M := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hMh : 0 < M * ‖h‖ := by positivity
  set ε := C₁ * M⁻¹ ^ β * (m * 2 ^ m / 2) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hS0 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ g ^ 2 * |Δ_[h]^[m] u x|).trans (hS x hx)
  have hpow : ‖h‖ ^ σ * ‖h‖ ^ α ≤ ‖h‖ ^ τ := by
    rw [← Real.rpow_add hh0]
    exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hτσ
  rcases lt_or_ge (g / 4) (M * ‖h‖) with hreg | hreg
  · -- the step is not small compared with the distance to the boundary
    have h1 : g ^ 2 ≤ 16 * M ^ 2 * ‖h‖ ^ 2 := by nlinarith
    have h2 : ‖h‖ ^ 2 * ‖h‖ ^ α ≤ ‖h‖ ^ τ := by
      refine le_trans ?_ hpow
      gcongr
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hσ.le
    have h3 : g ^ 2 * |Δ_[h]^[m] u x| ≤ 16 * M ^ 2 * 2 ^ m * ((A + F) * ‖h‖ ^ τ) := by
      calc _ ≤ 16 * M ^ 2 * ‖h‖ ^ 2 * (2 ^ m * A * ‖h‖ ^ α) := by gcongr; exact hG x
        _ = 16 * M ^ 2 * 2 ^ m * (A * (‖h‖ ^ 2 * ‖h‖ ^ α)) := by ring
        _ ≤ _ := by gcongr; linarith
    have h4 : 0 ≤ g ^ 2 * |Δ_[h + h]^[m] u x| := by positivity
    have h5 : 0 ≤ 4 * ε * S := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ m)
    linarith
  · set D := g / 2 with hD
    have hD0 : 0 < D := by positivity
    have hD1 : D ≤ 1 := by linarith
    have hW : ∀ y ∈ ball x D, |Δ_[h]^[m] u y| ≤ 4 * S / g ^ 2 := fun y hy ↦ by
      have h1 : ‖y‖ < ‖x‖ + D := by
        rw [mem_ball, dist_eq_norm] at hy
        linarith [norm_sub_norm_le y x]
      have h2 := hS y (by rw [mem_ball_zero_iff]; linarith)
      have h3 : g ^ 2 / 4 ≤ (3 / 4 - ‖y‖) ^ 2 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (Δ_[h]^[m] u y))]
    have hbs : ball x (D / 2) ⊆ ball 0 (3 / 4) := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le y x]
    set P := 4 * S / g ^ 2 + (M * ‖h‖) ^ σ * (F * ‖h‖ ^ α + 2 ^ m * A * ‖h‖ ^ α * D ^ (-σ)) with hP
    have key := two_pow_mul_abs_fwdDiff_iter_le h m u x (B := C₁ * M⁻¹ ^ β * P) fun j hj ↦ by
      have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      have hmem : ∀ i : ℕ, (i : ℝ) ≤ m → x + i • h ∈ ball x (M * ‖h‖ / 2) := fun i hi ↦ by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        refine (norm_nsmul_le).trans_lt ?_
        nlinarith
      rw [fwdDiff_iter_succ_apply, add_assoc, ← succ_nsmul]
      refine (hol _ D (M * ‖h‖) x hMh (by linarith) hbs hW _
        (hmem (j + 1) (by push_cast; exact hj')) _ (hmem j (by linarith))).trans (le_of_eq ?_)
      have e : dist (x + (j + 1) • h) (x + j • h) / (M * ‖h‖) = M⁻¹ := by
        rw [dist_eq_norm, succ_nsmul, add_sub_add_left_eq_sub, add_sub_cancel_left]
        field_simp
      rw [e]
    have hPle := sq_mul_bound_le (m := m) hσ hA hF hg0 (hg1.trans (by norm_num)) hM0 hh0 hpow
      (S := S)
    rw [← hD, ← hP] at hPle
    have h7 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ g ^ 2)
    have h8 := mul_le_mul_of_nonneg_left hPle hε0
    have e5 : g ^ 2 * (|Δ_[h + h]^[m] u x| + m * 2 ^ m * (C₁ * M⁻¹ ^ β * P) / 2) =
        g ^ 2 * |Δ_[h + h]^[m] u x| + ε * (g ^ 2 * P) := by rw [hεdef]; ring
    rw [e5] at h7
    have h9 : ε * (4 * M ^ 2 * 2 ^ m * ((A + F) * ‖h‖ ^ τ)) ≤
        2 ^ m * (16 * M ^ 2 * 2 ^ m) * ((A + F) * ‖h‖ ^ τ) := by
      have h10 : 0 ≤ 4 * M ^ 2 * 2 ^ m * ((A + F) * ‖h‖ ^ τ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hε h10, mul_le_mul_of_nonneg_right h2m h10]
    linarith

/-- **Decay of differences.** Let `|u(x) − u(y)| ≤ A |x − y|^α` on `ℝᵈ`, `α ≥ 0`, and let the
differences `Δ_h^m u`, `‖h‖ ≤ 1/(4m)`, satisfy the extremal inequalities in `B_{3/4}` with the
right-hand side `F ‖h‖^α`. Then `|Δ_h^m u| ≤ C (A + F) ‖h‖^τ` in `B_{1/2}` for `α ≤ τ ≤ σ + α` and
`τ ≤ τ₀ < m`. The constant is uniform for `σ ∈ [σ₀, 2)`. -/
theorem exists_abs_fwdDiff_iter_le_rpow (hd : 0 < d) {σ₀ τ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) {m : ℕ} (hm : m ≠ 0) (hτ₀ : τ₀ < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (α τ A F : ℝ) (u : E → ℝ),
      0 ≤ τ → τ ≤ τ₀ → τ ≤ σ + α → 0 ≤ A → 0 ≤ F →
      (∀ x y, |u x - u y| ≤ A * ‖x - y‖ ^ α) →
      (∀ h : E, m * ‖h‖ ≤ 1 / 4 →
        IsNonlocalPucciSub σ lam Lam (fun _ ↦ -(F * ‖h‖ ^ α)) (ball 0 (3 / 4)) (Δ_[h]^[m] u) ∧
        IsNonlocalPucciSuper σ lam Lam (fun _ ↦ F * ‖h‖ ^ α) (ball 0 (3 / 4)) (Δ_[h]^[m] u)) →
      ∀ h : E, m * ‖h‖ < 1 / 4 → ∀ x ∈ ball (0 : E) (1 / 2),
        |Δ_[h]^[m] u x| ≤ C * (A + F) * ‖h‖ ^ τ := by
  obtain ⟨β, C₁, hβ, hC₁, hol⟩ := exists_holder_isNonlocalPucci_near_far (d := d) hd hl hlL hσ₀
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hq : (2 : ℝ) ^ τ₀ < 2 ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hτ₀
  set δ : ℝ := (2 ^ m - 2 ^ τ₀) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h2τ : (0 : ℝ) < 2 ^ τ₀ := by positivity
  -- the choice of `M`
  obtain ⟨M, hM, hMε1, hMε⟩ : ∃ M : ℝ, 2 * m + 1 ≤ M ∧ C₁ * M⁻¹ ^ β * (m * 2 ^ m / 2) ≤ 1 ∧
      4 * (C₁ * M⁻¹ ^ β * (m * 2 ^ m / 2)) ≤ δ := by
    have h1 : Filter.Tendsto (fun M : ℝ ↦ C₁ * M⁻¹ ^ β * (m * 2 ^ m / 2)) Filter.atTop
        (nhds (C₁ * 0 * (m * 2 ^ m / 2))) := by
      refine ((Filter.Tendsto.const_mul C₁ ?_).mul_const _)
      have := tendsto_inv_atTop_zero (𝕜 := ℝ) |>.rpow_const (p := β) (Or.inr hβ.le)
      rwa [Real.zero_rpow hβ.ne'] at this
    rw [mul_zero, zero_mul] at h1
    obtain ⟨M, h2, h3, h4⟩ := ((Filter.eventually_ge_atTop (2 * (m : ℝ) + 1)).and
      ((h1.eventually (ge_mem_nhds one_pos)).and
        (h1.eventually (ge_mem_nhds (by positivity : 0 < δ / 4))))).exists
    exact ⟨M, h2, h3, by linarith⟩
  set R : ℝ := 2 ^ m * (16 * M ^ 2 * 2 ^ m) with hR
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := by positivity
  set Q : ℝ := R / δ with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨16 * Q, by positivity,
    fun σ hσ0 hσ α τ A F u hτ0 hττ hτσ hA hF hu heq h hh x hx ↦ ?_⟩
  have hσ' : 0 < σ := hσ₀.trans_le hσ0
  -- the difference with step `h` is bounded by `2^m A ‖h‖^α`
  have hG : ∀ (h y : E), |Δ_[h]^[m] u y| ≤ 2 ^ m * A * ‖h‖ ^ α := fun h y ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (abs_fwdDiff_iter_succ_le_of_holder hu h k y).trans ?_
    rw [← mul_assoc]
    gcongr
    · exact one_le_two
    · exact k.le_succ
  rcases eq_or_ne h 0 with rfl | h0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have : Δ_[(0 : E)]^[k + 1] u x = 0 := by
      rw [fwdDiff_iter_succ_apply, add_zero, sub_self]
    rw [Nat.succ_eq_add_one, this, abs_zero]
    positivity
  have hstep : ∀ (h : E), h ≠ 0 → m * ‖h‖ ≤ 1 / 4 → ∀ S, (∀ x ∈ ball (0 : E) (3 / 4),
      (3 / 4 - ‖x‖) ^ 2 * |Δ_[h]^[m] u x| ≤ S) → ∀ x ∈ ball (0 : E) (3 / 4),
      2 ^ m * ((3 / 4 - ‖x‖) ^ 2 * |Δ_[h]^[m] u x|) ≤
        (3 / 4 - ‖x‖) ^ 2 * |Δ_[h + h]^[m] u x| + δ * S + R * ((A + F) * ‖h‖ ^ τ) := by
    intro h h0 hh S hS x hx
    have hh0 := norm_pos_iff.2 h0
    have hS0 : 0 ≤ S := (mul_nonneg (sq_nonneg _) (abs_nonneg _)).trans (hS x hx)
    obtain ⟨e1, e2⟩ := heq h hh
    have h1 := weighted_step (τ := τ) (F := F) hC₁ hσ hτσ hA hF hM hh0 (by nlinarith) (hG h)
      (fun W D ρ x hρ hρD hsub hW ↦ hol σ hσ0 hσ _ W _ D ρ _ x (by positivity) (by positivity)
        hρ hρD (e1.mono hsub fun _ _ ↦ le_rfl) (e2.mono hsub fun _ _ ↦ le_rfl) hW (hG h))
      hMε1 hS hx
    have h2 := mul_le_mul_of_nonneg_right hMε hS0
    linarith
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hδm : δ / 2 ^ m < 1 := by rw [div_lt_one h2m, hδ]; linarith
  have habs : ∀ (h : E), h ≠ 0 → m * ‖h‖ ≤ 1 / 4 → (∀ x ∈ ball (0 : E) (3 / 4),
      (3 / 4 - ‖x‖) ^ 2 * |Δ_[h + h]^[m] u x| ≤ 2 ^ τ₀ * Q * ((A + F) * ‖h‖ ^ τ)) →
      ∀ x ∈ ball (0 : E) (3 / 4),
        (3 / 4 - ‖x‖) ^ 2 * |Δ_[h]^[m] u x| ≤ Q * ((A + F) * ‖h‖ ^ τ) := by
    intro h h0 hh h2 x hx
    set K := (A + F) * ‖h‖ ^ τ
    have h3 := le_div_of_forall_le_mul_add (s := ball (0 : E) (3 / 4))
      (a := fun x ↦ (3 / 4 - ‖x‖) ^ 2 * |Δ_[h]^[m] u x|) (S₀ := 2 ^ m * A * ‖h‖ ^ α)
      (b := (2 ^ τ₀ * Q * K + R * K) / 2 ^ m) hδm (fun x hx ↦ ?_) (fun S hS x hx ↦ ?_) x hx
    · refine h3.trans (le_of_eq ?_)
      have e1 : (2 : ℝ) ^ m = 2 ^ τ₀ + 2 * δ := by rw [hδ]; ring
      have e2 : R = Q * δ := by rw [hQ, div_mul_cancel₀ _ hδ0.ne']
      have e3 : (2 : ℝ) ^ m - δ ≠ 0 := by rw [e1]; linarith
      rw [one_sub_div h2m.ne', div_div_div_cancel_right₀ h2m.ne', div_eq_iff e3, e2]
      linear_combination -Q * K * e1
    · have hx' : ‖x‖ < 3 / 4 := by simpa using hx
      have h4 : (3 / 4 - ‖x‖) ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      calc _ ≤ 1 * |Δ_[h]^[m] u x| := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hG h x
    · have h4 := hstep h h0 hh S hS x hx
      have h5 := h2 x hx
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h2m]
      linarith
  have main := dyadic_induction (ρ := 1 / (4 * m))
    (P := fun h : E ↦ ∀ x ∈ ball (0 : E) (3 / 4),
      (3 / 4 - ‖x‖) ^ 2 * |Δ_[h]^[m] u x| ≤ Q * ((A + F) * ‖h‖ ^ τ))
    (fun h hl hu x hx ↦ ?_) (fun h hh ih ↦ ?_) h0 (by rw [lt_div_iff₀ (by positivity)]; linarith) x
    (ball_subset_ball (by norm_num) hx)
  · have hx' : ‖x‖ < 1 / 2 := by simpa using hx
    have h1 : 1 / 16 ≤ (3 / 4 - ‖x‖) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Δ_[h]^[m] u x))
    linarith
  · -- steps of size one
    have hh0 : 0 < ‖h‖ := (by positivity : 0 < 1 / (4 * (m : ℝ)) / 2).trans_le hl
    have hmh : 1 / 8 ≤ m * ‖h‖ := by
      rw [div_div, div_le_iff₀ (by positivity)] at hl
      linarith
    have hh1 : ‖h‖ ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hu
      nlinarith
    have hx' : ‖x‖ < 3 / 4 := by simpa using hx
    have h1 : (3 / 4 - ‖x‖) ^ 2 ≤ 16 * M ^ 2 * ‖h‖ ^ 2 := by
      have h2 : 1 / 4 ≤ M * ‖h‖ := by nlinarith
      nlinarith [norm_nonneg x]
    have h2 : ‖h‖ ^ 2 * ‖h‖ ^ α ≤ ‖h‖ ^ τ := by
      rw [← Real.rpow_two, ← Real.rpow_add hh0]
      exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by linarith)
    have hRQ : 16 * M ^ 2 * 2 ^ m ≤ Q := by
      rw [hQ, le_div_iff₀ hδ0, hR, mul_comm]
      gcongr
      rw [hδ]
      linarith
    calc _ ≤ 16 * M ^ 2 * ‖h‖ ^ 2 * (2 ^ m * A * ‖h‖ ^ α) := by gcongr; exact hG h x
      _ = 16 * M ^ 2 * 2 ^ m * (A * (‖h‖ ^ 2 * ‖h‖ ^ α)) := by ring
      _ ≤ Q * ((A + F) * ‖h‖ ^ τ) := by gcongr; linarith
  · rcases eq_or_ne h 0 with rfl | h0
    · simpa using ih
    refine habs h h0 ?_ fun x hx ↦ ?_
    · rw [div_div, lt_div_iff₀ (by positivity)] at hh
      linarith
    · have h1 := ih x hx
      rw [two_smul] at h1
      refine h1.trans ?_
      have h2 : ‖h + h‖ ^ τ = 2 ^ τ * ‖h‖ ^ τ := by
        rw [← two_smul ℝ, norm_smul, Real.norm_ofNat, Real.mul_rpow zero_le_two (norm_nonneg _)]
      have h3 : (2 : ℝ) ^ τ ≤ 2 ^ τ₀ := Real.rpow_le_rpow_of_exponent_le one_le_two hττ
      rw [h2]
      calc _ = 2 ^ τ * (Q * ((A + F) * ‖h‖ ^ τ)) := by ring
        _ ≤ 2 ^ τ₀ * (Q * ((A + F) * ‖h‖ ^ τ)) := by gcongr
        _ = _ := by ring

end EllipticRegularity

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
    rw [Real.rpow_neg (by positivity) 2, Real.rpow_two] at h1
    calc _ ≤ g ^ 2 * ((g / 2) ^ 2)⁻¹ := by gcongr
      _ = 4 := by field_simp; norm_num
  have hMσ : M ^ σ ≤ M ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hM0 hσ.le
  have h1 : g ^ 2 * F ≤ 2 ^ m * F := by
    gcongr
    exact (pow_le_one₀ hg0.le hg1).trans h2m
  have h2 : 2 ^ m * A * (g ^ 2 * (g / 2) ^ (-σ)) ≤ 2 ^ m * A * 4 := by gcongr
  have h3 : 0 ≤ 2 ^ m * F := by positivity
  rw [Real.mul_rpow (by linarith) ht0.le, mul_add, mul_div_cancel₀ _ (by positivity)]
  calc _ = 4 * S + M ^ σ * (g ^ 2 * F + 2 ^ m * A * (g ^ 2 * (g / 2) ^ (-σ))) *
        (t ^ σ * t ^ α) := by ring
    _ ≤ 4 * S + M ^ 2 * (4 * 2 ^ m * (A + F)) * t ^ τ := by gcongr; linarith
    _ = _ := by ring

/-- The weighted bound for steps which are not small compared with the distance `g` to the
boundary. -/
private theorem sq_mul_le_of_le_mul {α τ A F M g t W : ℝ} {m : ℕ} (hτ : τ ≤ 2 + α) (hA : 0 ≤ A)
    (hF : 0 ≤ F) (hg0 : 0 ≤ g) (hg : g ≤ 4 * M * t) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hW : W ≤ 2 ^ m * A * t ^ α) :
    g ^ 2 * W ≤ 16 * M ^ 2 * 2 ^ m * ((A + F) * t ^ τ) := by
  have h2 : t ^ 2 * t ^ α ≤ t ^ τ := by
    rw [← Real.rpow_two, ← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hτ
  calc _ ≤ g ^ 2 * (2 ^ m * A * t ^ α) := by gcongr
    _ ≤ (4 * M * t) ^ 2 * (2 ^ m * A * t ^ α) := by gcongr
    _ = 16 * M ^ 2 * 2 ^ m * (A * (t ^ 2 * t ^ α)) := by ring
    _ ≤ _ := by gcongr; linarith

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
  have hM0 : 1 ≤ M := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hMh : 0 < M * ‖h‖ := by positivity
  set ε := C₁ * M⁻¹ ^ β * (m * 2 ^ m / 2) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hS0 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ g ^ 2 * |Δ_[h]^[m] u x|).trans (hS x hx)
  rcases lt_or_ge (g / 4) (M * ‖h‖) with hreg | hreg
  · -- the step is not small compared with the distance to the boundary
    have h3 := mul_le_mul_of_nonneg_left (sq_mul_le_of_le_mul (τ := τ) (M := M) (F := F)
      (by linarith) hA hF hg0.le (by linarith) hh0 hh1 (hG x)) (by positivity : (0 : ℝ) ≤ 2 ^ m)
    have h4 : 0 ≤ g ^ 2 * |Δ_[h + h]^[m] u x| + 4 * ε * S := by positivity
    linarith
  · have hball {r : ℝ} {y : E} (hy : y ∈ ball x r) : ‖y‖ < ‖x‖ + r := by
      linarith [norm_sub_norm_le y x, mem_ball_iff_norm.1 hy]
    have hW (y : E) (hy : y ∈ ball x (g / 2)) : |Δ_[h]^[m] u y| ≤ 4 * S / g ^ 2 := by
      have h1 := hball hy
      have h3 : (g / 2) ^ 2 ≤ (3 / 4 - ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [le_div_iff₀ (by positivity)]
      linarith [hS y (by rw [mem_ball_zero_iff]; linarith),
        mul_le_mul_of_nonneg_right h3 (abs_nonneg (Δ_[h]^[m] u y))]
    set P := 4 * S / g ^ 2 +
      (M * ‖h‖) ^ σ * (F * ‖h‖ ^ α + 2 ^ m * A * ‖h‖ ^ α * (g / 2) ^ (-σ))
    have key := two_pow_mul_abs_fwdDiff_iter_le h m u x (B := C₁ * M⁻¹ ^ β * P) fun j hj ↦ by
      have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      have hmem (i : ℕ) (hi : (i : ℝ) ≤ m) : x + i • h ∈ ball x (M * ‖h‖ / 2) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        refine (norm_nsmul_le).trans_lt ?_
        nlinarith
      have e : dist (x + (j + 1) • h) (x + j • h) / (M * ‖h‖) = M⁻¹ := by
        rw [dist_eq_norm, succ_nsmul, add_sub_add_left_eq_sub, add_sub_cancel_left]
        field_simp
      rw [fwdDiff_iter_succ_apply, add_assoc, ← succ_nsmul, ← e]
      exact hol _ (g / 2) (M * ‖h‖) x hMh (by linarith) (fun y hy ↦ by
        rw [mem_ball_zero_iff]; linarith [hball hy]) hW _ (hmem (j + 1) (by push_cast; exact hj'))
        _ (hmem j (by linarith))
    have hPle : g ^ 2 * P ≤ 4 * S + 4 * M ^ 2 * 2 ^ m * ((A + F) * ‖h‖ ^ τ) :=
      sq_mul_bound_le hσ hA hF hg0 (by linarith) hM0 hh0 (by
        rw [← Real.rpow_add hh0]
        exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hτσ)
    have h7 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ g ^ 2)
    have h8 := mul_le_mul_of_nonneg_left hPle hε0
    have e5 : g ^ 2 * (|Δ_[h + h]^[m] u x| + m * 2 ^ m * (C₁ * M⁻¹ ^ β * P) / 2) =
        g ^ 2 * |Δ_[h + h]^[m] u x| + ε * (g ^ 2 * P) := by rw [hεdef]; ring
    have h10 : 0 ≤ 4 * M ^ 2 * 2 ^ m * ((A + F) * ‖h‖ ^ τ) := by positivity
    have h9 := (mul_le_mul_of_nonneg_right hε h10).trans (mul_le_mul_of_nonneg_right h2m h10)
    linarith [mul_nonneg (zero_le_one.trans h2m) h10]

/-- **The step of the induction over dyadic scales**: if `(q + 2 δ) a ≤ b + δ S + R K` whenever
`a ≤ S`, then the bound `q R K / δ` for `b` implies the bound `R K / δ` for `a`. -/
private theorem le_div_mul_of_forall_le_add {X : Type*} {s : Set X} {a b : X → ℝ}
    {p q δ R K S₀ : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hp : p = q + 2 * δ) (h0 : ∀ x ∈ s, a x ≤ S₀)
    (h : ∀ S, (∀ x ∈ s, a x ≤ S) → ∀ x ∈ s, p * a x ≤ b x + δ * S + R * K)
    (hb : ∀ x ∈ s, b x ≤ q * (R / δ) * K) (x : X) (hx : x ∈ s) : a x ≤ R / δ * K := by
  have hp0 : 0 < p := by linarith
  refine (le_div_of_forall_le_mul_add (θ := δ / p) (b := (q * (R / δ) * K + R * K) / p)
    ((div_lt_one hp0).2 (by linarith)) h0 (fun S hS x hx ↦ ?_) x hx).trans_eq ?_
  · rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hp0]
    linarith [h S hS x hx, hb x hx]
  · have h1 : p - δ ≠ 0 := by linarith
    rw [one_sub_div hp0.ne', div_div_div_cancel_right₀ hp0.ne', div_eq_iff h1, hp]
    field_simp
    ring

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
      C₁ * M⁻¹ ^ β * (m * 2 ^ m / 2) ≤ δ / 4 := by
    have h1 := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).rpow_const (.inr hβ.le)).const_mul
      C₁).mul_const (m * 2 ^ m / 2 : ℝ)
    rw [Real.zero_rpow hβ.ne', mul_zero, zero_mul] at h1
    exact ((Filter.eventually_ge_atTop _).and ((h1.eventually (ge_mem_nhds one_pos)).and
      (h1.eventually (ge_mem_nhds (by positivity))))).exists
  set R : ℝ := 2 ^ m * (16 * M ^ 2 * 2 ^ m) with hR
  have hM0 : 0 < M := by linarith
  refine ⟨16 * (R / δ), by positivity,
    fun σ hσ0 hσ α τ A F u hτ0 hττ hτσ hA hF hu heq h hh x hx ↦ ?_⟩
  -- the difference with step `h` is bounded by `2^m A ‖h‖^α`
  have hG (h y : E) : |Δ_[h]^[m] u y| ≤ 2 ^ m * A * ‖h‖ ^ α := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (abs_fwdDiff_iter_succ_le_of_holder hu h k y).trans ?_
    rw [← mul_assoc]
    gcongr
    · exact one_le_two
    · exact k.le_succ
  rcases eq_or_ne h 0 with rfl | h0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [fwdDiff_iter_succ_apply, add_zero, sub_self, abs_zero]
    positivity
  have main := dyadic_induction (ρ := 1 / (4 * m))
    (P := fun h : E ↦ ∀ x ∈ ball (0 : E) (3 / 4),
      (3 / 4 - ‖x‖) ^ 2 * |Δ_[h]^[m] u x| ≤ R / δ * ((A + F) * ‖h‖ ^ τ))
    (fun h hl hu x hx ↦ ?_) (fun h hh ih ↦ ?_) h0 (by rw [lt_div_iff₀ (by positivity)]; linarith) x
    (ball_subset_ball (by norm_num) hx)
  · have hx' : ‖x‖ < 1 / 2 := by simpa using hx
    have h1 : (1 / 4) ^ 2 ≤ (3 / 4 - ‖x‖) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (Δ_[h]^[m] u x))]
  · -- steps of size one
    have hx' : ‖x‖ < 3 / 4 := by simpa using hx
    rw [div_div, div_le_iff₀ (by positivity)] at hl
    rw [lt_div_iff₀ (by positivity)] at hu
    refine (sq_mul_le_of_le_mul (τ := τ) (M := M) (F := F) (by linarith) hA hF (by linarith)
      (by nlinarith [norm_nonneg x, norm_nonneg h]) (by nlinarith) (by nlinarith)
      (hG h x)).trans ?_
    gcongr
    rw [le_div_iff₀ hδ0, hR, mul_comm]
    gcongr
    linarith
  · rcases eq_or_ne h 0 with rfl | h0
    · simpa using ih
    have hh0 := norm_pos_iff.2 h0
    rw [div_div, lt_div_iff₀ (by positivity)] at hh
    have hh4 : m * ‖h‖ ≤ 1 / 4 := by linarith
    obtain ⟨e1, e2⟩ := heq h hh4
    refine le_div_mul_of_forall_le_add (p := 2 ^ m) (q := 2 ^ τ₀) (S₀ := 2 ^ m * A * ‖h‖ ^ α)
      (b := fun x ↦ (3 / 4 - ‖x‖) ^ 2 * |Δ_[h + h]^[m] u x|) hδ0 h2τ (by rw [hδ]; ring)
      (fun x hx ↦ ?_) (fun S hS x hx ↦ ?_) fun x hx ↦ ?_
    · have hx' : ‖x‖ < 3 / 4 := by simpa using hx
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by linarith)
        (by linarith [norm_nonneg x]))).trans (hG h x)
    · have hS0 : 0 ≤ S := (mul_nonneg (sq_nonneg _) (abs_nonneg _)).trans (hS x hx)
      have h1 := weighted_step (τ := τ) (F := F) hC₁ hσ hτσ hA hF hM hh0 (by nlinarith) (hG h)
        (fun W D ρ x hρ hρD hsub hW ↦ hol σ hσ0 hσ _ W _ D ρ _ x (by positivity) (by positivity)
          hρ hρD (e1.mono hsub fun _ _ ↦ le_rfl) (e2.mono hsub fun _ _ ↦ le_rfl) hW (hG h))
        hMε1 hS hx
      linarith [mul_le_mul_of_nonneg_right hMε hS0]
    · have h1 := ih x hx
      rw [two_smul] at h1
      have h2 : ‖h + h‖ ^ τ = 2 ^ τ * ‖h‖ ^ τ := by
        rw [← two_smul ℝ, norm_smul, Real.norm_ofNat, Real.mul_rpow zero_le_two (norm_nonneg _)]
      calc _ ≤ 2 ^ τ * (R / δ) * ((A + F) * ‖h‖ ^ τ) := h1.trans_eq (by rw [h2]; ring)
        _ ≤ _ := by gcongr; exact one_le_two

end EllipticRegularity

import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Data.Energy
import PDEResLib.EllipticRegularity.Parabolic.Energy.ScaledGradient
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Nash

/-!
# The bound of solutions with zero initial value by the data

Let `u` be a weak subsolution of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` on `(T₀, T₁) × ℝᵈ` with initial
value zero, where `T₁ − T₀ = R²` and the data vanishes outside a set of measure at most
`m R^{d+2}`. If `f ∈ L^q` with `q > (d + 2)/2`, `q ≥ 2`, and `F ∈ L^s` with `s > d + 2`, then
`u ≤ C (R^{1 − (d+2)/s} ‖F‖_{L^s} + R^{2 − (d+2)/q} ‖f‖_{L^q})` almost everywhere.

## Main results

* `integral_sq_le_of_slices`: the square integral over the space-time in terms of the gradient, the
  measure of the support and the largest square integral on the slices.
* `exists_ae_le_of_hasInitialValue_zero`: the bound for subsolutions.

## Implementation notes

The proof is Stampacchia's iteration of the levels on the whole space, without cutoff functions.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

/-- Absorption of a square root. -/
private theorem le_of_le_add_mul_sqrt {Z P Q : ℝ} (hZ : 0 ≤ Z) (h : Z ≤ P + 2 * Q * √Z) :
    Z ≤ 2 * P + 4 * Q ^ 2 := by
  nlinarith [sq_nonneg (√Z - 2 * Q), Real.sq_sqrt hZ]

/-- **Iteration of the levels** in normalized form: `θ k` is the measure of the superlevel set and
`Z k` the square integral of the truncation at the level `k`. -/
private theorem exists_level_eq_zero {C₂ C₃ ε : ℝ} (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (N : ℝ) (θ Z : ℝ → ℝ), 0 < N → (∀ k, 0 < k → 0 ≤ θ k) →
      (∀ k h, 0 < k → k ≤ h → θ h ≤ θ k) → Z 0 ≤ C₃ * N ^ 2 →
      (∀ k h, 0 ≤ k → k < h → (h - k) ^ 2 * θ h ≤ Z k) →
      (∀ k, 0 < k → θ k ≤ 1 → Z k ≤ C₂ * N ^ 2 * θ k ^ (1 + ε)) → θ (2 * (L * N)) = 0 := by
  set δ : ℝ := (4 * C₂) ^ (-1 / ε) * 4 ^ (-1 / ε ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  set L : ℝ := 1 + C₃ + C₃ / δ with hL
  have hL1 : 1 ≤ L := by
    have : 0 ≤ C₃ / δ := by positivity
    linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  refine ⟨L, by linarith, fun N θ Z hN h0 hanti hZ0 hcheb hrec ↦ ?_⟩
  have hLN : 0 < L * N := mul_pos (by linarith) hN
  have hθ0 : θ (L * N) ≤ C₃ / L ^ 2 := by
    have h1 := (hcheb 0 (L * N) le_rfl hLN).trans hZ0
    rw [le_div_iff₀ (by positivity)]
    rw [sub_zero, mul_pow] at h1
    have h2 : 0 < N ^ 2 := by positivity
    nlinarith
  have hθ1 : θ (L * N) ≤ 1 := by
    refine hθ0.trans ((div_le_one (by positivity)).2 (le_trans ?_ hL2))
    have : 0 ≤ C₃ / δ := by positivity
    linarith
  have hθδ : θ (L * N) ≤ δ := by
    refine hθ0.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have h1 : C₃ / δ ≤ L ^ 2 := le_trans (by linarith) hL2
    rw [div_le_iff₀ hδ0] at h1
    linarith
  set ℓ : ℕ → ℝ := fun n ↦ L * N * (2 - (1 / 2) ^ n) with hℓ
  have hp (n : ℕ) : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp0 (n : ℕ) : 0 < ((1 : ℝ) / 2) ^ n := by positivity
  have hℓ1 (n : ℕ) : L * N ≤ ℓ n := le_mul_of_one_le_right hLN.le (by linarith [hp n])
  have hℓ0 (n : ℕ) : 0 < ℓ n := hLN.trans_le (hℓ1 n)
  have hstep (n : ℕ) : ℓ (n + 1) - ℓ n = L * N * (1 / 2) ^ (n + 1) := by
    simp only [hℓ, pow_succ]
    ring
  have hY : Tendsto (fun n ↦ θ (ℓ n)) atTop (𝓝 0) := by
    refine tendsto_zero_of_recurrence (C := 4 * C₂) (b := 4) (by positivity) (by norm_num) hε
      (fun n ↦ h0 _ (hℓ0 n)) (fun n ↦ ?_) ?_
    · have h1 : ℓ n < ℓ (n + 1) := by
        rw [← sub_pos, hstep]
        positivity
      have h2 := (hcheb _ _ (hℓ0 n).le h1).trans
        (hrec _ (hℓ0 n) ((hanti _ _ hLN (hℓ1 n)).trans hθ1))
      have h3 : 0 ≤ θ (ℓ n) ^ (1 + ε) := Real.rpow_nonneg (h0 _ (hℓ0 n)) _
      have h4 : 0 ≤ θ (ℓ (n + 1)) := h0 _ (hℓ0 _)
      have h5 : ((1 : ℝ) / 2) ^ (n + 1) * (1 / 2) ^ (n + 1) * (4 * 4 ^ n) = 1 := by
        rw [← pow_succ', ← mul_pow, ← mul_pow]
        norm_num
      rw [hstep] at h2
      have h6 : N ^ 2 * (L ^ 2 * θ (ℓ (n + 1))) ≤
          N ^ 2 * (4 * C₂ * 4 ^ n * θ (ℓ n) ^ (1 + ε)) := by
        calc N ^ 2 * (L ^ 2 * θ (ℓ (n + 1))) = (L * N * (1 / 2) ^ (n + 1)) ^ 2 *
              θ (ℓ (n + 1)) * (4 * 4 ^ n) := by
              linear_combination (-(N ^ 2 * L ^ 2 * θ (ℓ (n + 1)))) * h5
          _ ≤ C₂ * N ^ 2 * θ (ℓ n) ^ (1 + ε) * (4 * 4 ^ n) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      have h7 := le_of_mul_le_mul_left h6 (by positivity)
      exact (le_mul_of_one_le_left h4 (hL1.trans hL2)).trans h7
    · simpa [hℓ, show (2 : ℝ) - 1 = 1 by norm_num] using hθδ
  refine le_antisymm (ge_of_tendsto' hY fun n ↦ hanti _ _ (hℓ0 n) ?_) (h0 _ (by linarith))
  simp only [hℓ]
  nlinarith [hp0 n]

/-- The scaling of the norm of the field. -/
private theorem scale_field {x N R θ D s : ℝ} (hx : 0 ≤ x) (hR : 0 < R) (hθ : 0 ≤ θ)
    (h : R ^ (1 - D / s) * x ≤ N) :
    x ^ 2 * (R ^ D * θ) ^ (1 - 2 / s) ≤ N ^ 2 * (R ^ D * R ^ (-2 : ℝ)) * θ ^ (1 - 2 / s) := by
  have h1 : (R ^ (1 - D / s) * x) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have e : (R ^ D) ^ (1 - 2 / s) = (R ^ (1 - D / s)) ^ 2 * (R ^ D * R ^ (-2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le, ← Real.rpow_add hR,
      ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) hθ, e]
  calc _ = (R ^ (1 - D / s) * x) ^ 2 * (R ^ D * R ^ (-2 : ℝ)) * θ ^ (1 - 2 / s) := by ring
    _ ≤ _ := by gcongr

/-- The scaling of the norm of the source. -/
private theorem scale_source {x N R θ D q : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (h : R ^ (2 - D / q) * x ≤ N) :
    x * (R ^ D * θ) ^ (1 / 2 - 1 / q) ≤ N * (√(R ^ D) * R ^ (-2 : ℝ)) * θ ^ (1 / 2 - 1 / q) := by
  have e : (R ^ D) ^ (1 / 2 - 1 / q) = R ^ (2 - D / q) * (√(R ^ D) * R ^ (-2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le, ← Real.rpow_add hR,
      ← Real.rpow_add hR]
    congr 1
    ring
  rw [Real.mul_rpow (by positivity) hθ, e]
  calc _ = R ^ (2 - D / q) * x * (√(R ^ D) * R ^ (-2 : ℝ)) * θ ^ (1 / 2 - 1 / q) := by ring
    _ ≤ _ := by gcongr

/-- The normalized estimate of one level, with the choice of the radius in Nash's inequality. -/
private theorem level_step {D δ s q lam K₀ K₁ β R N x y a Y G : ℝ} (hD : D = δ + 2) (hδ : 0 < δ)
    (hlam : 0 < lam) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁) (hβ : 0 < β) (hR : 0 < R) (hN : 0 < N)
    (ha : 0 ≤ a) (ha1 : a ≤ R ^ D) (hY0 : 0 ≤ Y) (hG0 : 0 ≤ G)
    (hY : ∀ r, 0 < r → Y ≤ 2 * r ^ 2 * (K₁ * G / lam) + 2 * a / (β * r ^ δ) * (K₀ * G))
    (hG : G ≤ 2 / lam * (x ^ 2 * a ^ (1 - 2 / s)) + 2 * (y * a ^ (1 / 2 - 1 / q)) * √Y)
    (hx0 : 0 ≤ x) (hx : R ^ (1 - D / s) * x ≤ N) (hy : R ^ (2 - D / q) * y ≤ N) :
    Y / R ^ D ≤ (4 * (2 * K₁ / lam + 2 * K₀ / β) / lam + 4 * (2 * K₁ / lam + 2 * K₀ / β) ^ 2) *
      N ^ 2 * (a / R ^ D) ^ (1 + min (2 / D - 2 / s) (4 / D - 2 / q)) := by
  set C := 2 * K₁ / lam + 2 * K₀ / β with hC
  have hC0 : 0 < C := by positivity
  have hD0 : 0 < D := by linarith
  have hρ : 0 < R ^ D := by positivity
  rcases ha.eq_or_lt with rfl | ha0
  · have h1 : Y ≤ 0 := by
      by_contra! hlt
      have hc : 0 ≤ K₁ * G / lam := by positivity
      have h2 := hY (√(Y / (4 * (K₁ * G / lam + 1)))) (by positivity)
      rw [Real.sq_sqrt (by positivity), mul_zero, zero_div, zero_mul, add_zero] at h2
      have h3 : 2 * (Y / (4 * (K₁ * G / lam + 1))) * (K₁ * G / lam) ≤ Y / 2 := by
        rw [show 2 * (Y / (4 * (K₁ * G / lam + 1))) * (K₁ * G / lam) =
          Y / 2 * (K₁ * G / lam / (K₁ * G / lam + 1)) by
            field_simp
            norm_num]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      linarith
    rw [le_antisymm h1 hY0, zero_div]
    positivity
  set θ := a / R ^ D with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hρ).2 ha1
  have haθ : a = R ^ D * θ := by rw [hθ, mul_div_cancel₀ _ hρ.ne']
  have hR2 : R ^ 2 * R ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    norm_num
  have h1 : Y ≤ C * (R ^ 2 * θ ^ (2 / D)) * G := by
    refine (hY (R * θ ^ (1 / D)) (by positivity)).trans (le_of_eq ?_)
    have e1 : (R * θ ^ (1 / D)) ^ 2 = R ^ 2 * θ ^ (2 / D) := by
      rw [mul_pow, ← Real.rpow_natCast (θ ^ _), ← Real.rpow_mul hθ0.le]
      congr 2
      push_cast
      ring
    have e2 : a = R ^ 2 * θ ^ (2 / D) * (R * θ ^ (1 / D)) ^ δ := by
      rw [haθ, Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul hθ0.le,
        ← Real.rpow_natCast R 2]
      calc R ^ D * θ = R ^ (((2 : ℕ) : ℝ) + δ) * θ ^ (2 / D + 1 / D * δ) := by
            rw [show 2 / D + 1 / D * δ = 1 by
              field_simp
              linarith, Real.rpow_one, hD, add_comm δ]
            norm_num
        _ = _ := by
            rw [Real.rpow_add hR, Real.rpow_add hθ0]
            ring
    have h0 : 0 < (R * θ ^ (1 / D)) ^ δ := by positivity
    rw [e1]
    nth_rw 1 [e2]
    rw [hC]
    field_simp
  have h2 := scale_field hx0 hR hθ0.le hx
  have h3 := scale_source hR hθ0.le hy
  rw [← haθ] at h2 h3
  set Z := Y / R ^ D with hZ
  have hYZ : √Y = √(R ^ D) * √Z := by
    rw [← Real.sqrt_mul hρ.le, hZ, mul_div_cancel₀ _ hρ.ne']
  have h4 : G ≤ R ^ D * R ^ (-2 : ℝ) * (2 / lam * N ^ 2 * θ ^ (1 - 2 / s) +
      2 * (N * θ ^ (1 / 2 - 1 / q)) * √Z) := by
    refine hG.trans ?_
    have h5 : 2 * (y * a ^ (1 / 2 - 1 / q)) * √Y ≤
        2 * (N * (√(R ^ D) * R ^ (-2 : ℝ)) * θ ^ (1 / 2 - 1 / q)) * √Y := by gcongr
    have h6 : 2 / lam * (x ^ 2 * a ^ (1 - 2 / s)) ≤
        2 / lam * (N ^ 2 * (R ^ D * R ^ (-2 : ℝ)) * θ ^ (1 - 2 / s)) := by gcongr
    refine (add_le_add h6 h5).trans (le_of_eq ?_)
    rw [hYZ]
    linear_combination (2 * N * R ^ (-2 : ℝ) * θ ^ (1 / 2 - 1 / q) * √Z) * Real.mul_self_sqrt hρ.le
  have h5 : Z ≤ 2 * C / lam * N ^ 2 * (θ ^ (2 / D) * θ ^ (1 - 2 / s)) +
      2 * (C * N * (θ ^ (2 / D) * θ ^ (1 / 2 - 1 / q))) * √Z := by
    rw [hZ, div_le_iff₀ hρ, ← hZ]
    refine (h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))).trans (le_of_eq ?_)
    linear_combination (C * θ ^ (2 / D) * R ^ D * (2 / lam * N ^ 2 * θ ^ (1 - 2 / s) +
      2 * (N * θ ^ (1 / 2 - 1 / q)) * √Z)) * hR2
  have h6 := le_of_le_add_mul_sqrt (by positivity) h5
  set ε := min (2 / D - 2 / s) (4 / D - 2 / q)
  have h7 : θ ^ (2 / D) * θ ^ (1 - 2 / s) ≤ θ ^ (1 + ε) := by
    rw [← Real.rpow_add hθ0]
    refine Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 ?_
    linarith [min_le_left (2 / D - 2 / s) (4 / D - 2 / q)]
  have h8 : (θ ^ (2 / D) * θ ^ (1 / 2 - 1 / q)) ^ 2 ≤ θ ^ (1 + ε) := by
    rw [← Real.rpow_add hθ0, ← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
    refine Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 ?_
    have := min_le_right (2 / D - 2 / s) (4 / D - 2 / q)
    calc 1 + ε ≤ 1 + (4 / D - 2 / q) := by linarith
      _ = _ := by
        push_cast
        ring
  calc Z ≤ _ := h6
    _ = 4 * C / lam * N ^ 2 * (θ ^ (2 / D) * θ ^ (1 - 2 / s)) +
        4 * C ^ 2 * N ^ 2 * (θ ^ (2 / D) * θ ^ (1 / 2 - 1 / q)) ^ 2 := by ring
    _ ≤ 4 * C / lam * N ^ 2 * θ ^ (1 + ε) + 4 * C ^ 2 * N ^ 2 * θ ^ (1 + ε) := by gcongr
    _ = _ := by ring

/-- The normalized estimate at the level zero. -/
private theorem level_zero {D s q lam K₀ R N x y a Y G m : ℝ} (hlam : 0 < lam) (hK₀ : 0 < K₀)
    (hR : 0 < R) (hN : 0 < N) (ha : 0 ≤ a) (ham : a ≤ m * R ^ D) (hs : 0 ≤ 1 - 2 / s)
    (hq : 0 ≤ 1 / 2 - 1 / q) (hY0 : 0 ≤ Y) (hY : Y ≤ R ^ 2 * (K₀ * G))
    (hG : G ≤ 2 / lam * (x ^ 2 * a ^ (1 - 2 / s)) + 2 * (y * a ^ (1 / 2 - 1 / q)) * √Y)
    (hx0 : 0 ≤ x) (hx : R ^ (1 - D / s) * x ≤ N) (hy : R ^ (2 - D / q) * y ≤ N) :
    Y / R ^ D ≤ (4 * K₀ / lam * m ^ (1 - 2 / s) + 4 * (K₀ * m ^ (1 / 2 - 1 / q)) ^ 2) * N ^ 2 := by
  have hρ : 0 < R ^ D := by positivity
  set θ := a / R ^ D with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ m := (div_le_iff₀ hρ).2 ham
  have hm : 0 ≤ m := hθ0.trans hθ1
  have haθ : a = R ^ D * θ := by rw [hθ, mul_div_cancel₀ _ hρ.ne']
  have hR2 : R ^ 2 * R ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    norm_num
  have h2 := scale_field hx0 hR hθ0 hx
  have h3 := scale_source hR hθ0 hy
  rw [← haθ] at h2 h3
  set Z := Y / R ^ D with hZ
  have hYZ : √Y = √(R ^ D) * √Z := by
    rw [← Real.sqrt_mul hρ.le, hZ, mul_div_cancel₀ _ hρ.ne']
  have h2' : x ^ 2 * a ^ (1 - 2 / s) ≤ N ^ 2 * (R ^ D * R ^ (-2 : ℝ)) * m ^ (1 - 2 / s) :=
    h2.trans (by gcongr)
  have h3' : y * a ^ (1 / 2 - 1 / q) ≤
      N * (√(R ^ D) * R ^ (-2 : ℝ)) * m ^ (1 / 2 - 1 / q) := h3.trans (by gcongr)
  have h4 : G ≤ R ^ D * R ^ (-2 : ℝ) * (2 / lam * N ^ 2 * m ^ (1 - 2 / s) +
      2 * (N * m ^ (1 / 2 - 1 / q)) * √Z) := by
    refine hG.trans ?_
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3' zero_le_two)
      (Real.sqrt_nonneg Y)
    have h6 := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 2 / lam)
    refine (add_le_add h6 h5).trans (le_of_eq ?_)
    rw [hYZ]
    linear_combination (2 * N * R ^ (-2 : ℝ) * m ^ (1 / 2 - 1 / q) * √Z) * Real.mul_self_sqrt hρ.le
  have h5 : Z ≤ 2 * K₀ / lam * N ^ 2 * m ^ (1 - 2 / s) +
      2 * (K₀ * N * m ^ (1 / 2 - 1 / q)) * √Z := by
    rw [hZ, div_le_iff₀ hρ, ← hZ]
    refine (hY.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hK₀.le)
      (by positivity))).trans (le_of_eq ?_)
    linear_combination (K₀ * R ^ D * (2 / lam * N ^ 2 * m ^ (1 - 2 / s) +
      2 * (N * m ^ (1 / 2 - 1 / q)) * √Z)) * hR2
  refine (le_of_le_add_mul_sqrt (by positivity) h5).trans (le_of_eq ?_)
  ring

variable {d : ℕ+} {T₀ T₁ lam Lam B k : ℝ}
  {A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}

/-- The square integral of a function that vanishes outside a set `V` of finite measure:
`∫ g² ≤ 2 r² ∫ |∇g|² + 2 |V| / |B_r| ∫ g²`. -/
private theorem integral_sq_le_of_support {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Dg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hg : MemWkp volume ⊤ 2 1 g)
    (hDg : weakFDeriv volume ⊤ g =ᵐ[volume] Dg) (hg0 : ∀ x, 0 ≤ g x) (hgV : ∀ x ∉ V, g x = 0)
    (hV : Integrable (V.indicator fun _ ↦ (1 : ℝ))) {r : ℝ} (hr : 0 < r) :
    ∫ x, g x ^ 2 ≤ 2 * r ^ 2 * (∫ x, ‖Dg x‖ ^ 2) +
      2 * (∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) * ∫ x, g x ^ 2 := by
  have hg2 : MemLp g 2 volume := by simpa using hg.memLp
  have hD2 : MemLp (weakFDeriv volume ⊤ g) 2 volume := by simpa using hg.memLp_weakFDeriv le_rfl
  have hχs (x) : V.indicator (fun _ ↦ (1 : ℝ)) x ^ 2 = V.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ V <;> simp [hx]
  have hχ : MemLp (V.indicator fun _ ↦ (1 : ℝ)) 2 volume := by
    refine (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).2 ?_
    simpa only [hχs] using hV
  have hgχ (x) : g x = V.indicator (fun _ ↦ (1 : ℝ)) x * g x := by
    by_cases hx : x ∈ V <;> simp [hx, hgV]
  have hg1 : Integrable g := (hχ.integrable_mul hg2).congr (.of_forall fun x ↦ (hgχ x).symm)
  have e1 : (eLpNorm g 1 volume).toReal = ∫ x, g x := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg1.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hg1.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (hg0 x))
  have hcs : (∫ x, g x) ^ 2 ≤ (∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x) * ∫ x, g x ^ 2 := by
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two)
      (.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x) (.of_forall hg0)
      (by simpa using hχ) (by simpa using hg2)
    simp only [Real.rpow_two, ← hgχ, hχs, ← Real.sqrt_eq_rpow] at h1
    have h2 := pow_le_pow_left₀ (integral_nonneg hg0) h1 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ indicator_nonneg
      (fun _ _ ↦ zero_le_one) x), Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)] at h2
  have hv : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  set v := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) with hvdef
  have h := eLpNorm_two_le_mul_add hg hr
  rw [← ofReal_measureReal measure_ball_lt_top.ne, ← hvdef, ENNReal.ofReal_rpow_of_pos hv,
    ← ENNReal.ofReal_toReal hD2.eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal (memLp_one_iff_integrable.2 hg1).eLpNorm_ne_top, e1,
    ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (integral_nonneg hg0))] at h
  have h1 := ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (by positivity) (mul_nonneg (by positivity) (integral_nonneg hg0))) h
  have e2 : ∫ x, g x ^ 2 = (eLpNorm g 2 volume).toReal ^ 2 := by
    rw [toReal_eLpNorm_two_sq hg2]
    simp
  have e3 : ∫ x, ‖Dg x‖ ^ 2 = (eLpNorm (weakFDeriv volume ⊤ g) 2 volume).toReal ^ 2 := by
    rw [toReal_eLpNorm_two_sq hD2]
    exact integral_congr_ae (hDg.mono fun x hx ↦ by simp only [hx])
  have e4 : (v ^ (-(1 / 2) : ℝ)) ^ 2 = v⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le, ← Real.rpow_neg_one]
    norm_num
  have h2 : (eLpNorm g 2 volume).toReal ^ 2 ≤
      2 * (r * (eLpNorm (weakFDeriv volume ⊤ g) 2 volume).toReal) ^ 2 +
        2 * (v ^ (-(1 / 2) : ℝ) * ∫ x, g x) ^ 2 := by
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2).trans ?_
    nlinarith [sq_nonneg (r * (eLpNorm (weakFDeriv volume ⊤ g) 2 volume).toReal -
      v ^ (-(1 / 2) : ℝ) * ∫ x, g x)]
  rw [mul_pow, mul_pow, e4, ← e2, ← e3] at h2
  refine h2.trans (le_of_le_of_eq (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcs (by positivity)) zero_le_two) _) ?_)
  ring

/-- **The square integral over the space-time**: if `w ≥ 0` in `L²(H¹)` vanishes outside a set `V`
of finite measure and `∫ w(t)² ≤ M₀` for almost every `t`, then
`∫∫ w² ≤ 2 r² ∫∫ |∇w|² + 2 |V| M₀ / |B_r|` for every `r > 0`. -/
theorem integral_sq_le_of_slices {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {Dw : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hw : MemL2H1 T₀ T₁ ⊤ w Dw) (hw0 : ∀ z, 0 ≤ w z) {V : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hwV : ∀ z ∉ V, w z = 0) (hV : NullMeasurableSet V (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hVf : volume.restrict (Ioo T₀ T₁ ×ˢ univ) V ≠ ⊤) {M₀ : ℝ}
    (hM : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∫ x, w (t, x) ^ 2 ≤ M₀) {r : ℝ} (hr : 0 < r) :
    ∫ z in Ioo T₀ T₁ ×ˢ univ, w z ^ 2 ≤
      2 * r ^ 2 * (∫ z in Ioo T₀ T₁ ×ˢ univ, ‖Dw z‖ ^ 2) +
        2 * (volume.restrict (Ioo T₀ T₁ ×ˢ univ)).real V /
          volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) * M₀ := by
  have hi1 : IntegrableOn (fun z ↦ w z ^ 2) (Ioo T₀ T₁ ×ˢ univ) := hw.memLp.integrable_sq
  have hi2 : IntegrableOn (fun z ↦ ‖Dw z‖ ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
    hw.memLp_deriv.norm.integrable_sq
  have hi3 : IntegrableOn (V.indicator fun _ ↦ (1 : ℝ)) (Ioo T₀ T₁ ×ˢ univ) :=
    (integrable_indicator_iff₀ hV).2 (integrableOn_const hVf)
  have hsl : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
      Integrable fun x ↦ V.indicator (fun _ ↦ (1 : ℝ)) (t, x) := by
    have h := hi3
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h.prod_right_ae
  have e : (volume.restrict (Ioo T₀ T₁ ×ˢ univ)).real V =
      ∫ z in Ioo T₀ T₁ ×ˢ univ, V.indicator (fun _ ↦ (1 : ℝ)) z := by
    rw [integral_indicator₀ hV, setIntegral_const, smul_eq_mul, mul_one]
  have hv : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  rw [e, (setIntegral_prod_univ hi1).2, (setIntegral_prod_univ hi2).2,
    (setIntegral_prod_univ hi3).2]
  have h1 : ∫ t in Ioo T₀ T₁, ∫ x, w (t, x) ^ 2 ≤ ∫ t in Ioo T₀ T₁,
      (2 * r ^ 2 * (∫ x, ‖Dw (t, x)‖ ^ 2) +
        2 / volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) * M₀ *
          ∫ x, V.indicator (fun _ ↦ (1 : ℝ)) (t, x)) := by
    refine integral_mono_ae (setIntegral_prod_univ hi1).1
      (((setIntegral_prod_univ hi2).1.const_mul _).add
        ((setIntegral_prod_univ hi3).1.const_mul _)) ?_
    filter_upwards [hw.ae_memWkp, hsl, hM] with t h1 h2 h3
    have h4 := integral_sq_le_of_support (V := {x | (t, x) ∈ V}) h1.1 (by simpa using h1.2)
      (fun x ↦ hw0 _) (fun x hx ↦ hwV _ hx) h2 hr
    refine h4.trans ?_
    have h5 : 0 ≤ ∫ x, V.indicator (fun _ ↦ (1 : ℝ)) (t, x) :=
      integral_nonneg fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h6 : 2 * (∫ x, V.indicator (fun _ ↦ (1 : ℝ)) (t, x)) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) * (∫ x, w (t, x) ^ 2) ≤
        2 * (∫ x, V.indicator (fun _ ↦ (1 : ℝ)) (t, x)) /
          volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) * M₀ := by gcongr
    refine (add_le_add_right h6 _).trans (le_of_eq ?_)
    ring
  refine h1.trans (le_of_eq ?_)
  rw [integral_add ((setIntegral_prod_univ hi2).1.const_mul _)
    ((setIntegral_prod_univ hi3).1.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- Hölder's inequality on a set of finite measure, for the `L²` norm. -/
private theorem toReal_eLpNorm_two_restrict_le {X G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup G] {g : X → G} {p : ℝ≥0} (hp : 2 ≤ p) (hg : MemLp g p μ) {V : Set X}
    (hV : μ V ≠ ⊤) :
    (eLpNorm g 2 (μ.restrict V)).toReal ≤
      (eLpNorm g p μ).toReal * μ.real V ^ (1 / 2 - 1 / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le two_pos hp
  have he : 0 ≤ 1 / 2 - 1 / (p : ℝ) := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith [one_div_le_one_div_of_le two_pos this]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := p) (μ := μ.restrict V)
    (by exact_mod_cast hp) hg.aestronglyMeasurable.restrict
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.coe_toReal] at h1
  have h2 := h1.trans (mul_le_mul_left (eLpNorm_mono_measure g Measure.restrict_le_self) _)
  have h3 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hg.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg he hV)) h2
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h3

/-- **The source of the energy inequality** in terms of the norms of the data and the measure of a
set outside of which it vanishes. -/
theorem integral_energySource_le {q s : ℝ≥0} (hq : 2 ≤ q) (hs : 2 ≤ s) (hlam : 0 < lam)
    (hu : MemL2H1 T₀ T₁ ⊤ u Du) (hk : 0 ≤ k) (hf : MemLp f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF : MemLp F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    {V : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hVf : volume.restrict (Ioo T₀ T₁ ×ˢ univ) V ≠ ⊤)
    (hz : ∀ z ∉ V, energySource lam k f u F z = 0) :
    ∫ z in Ioo T₀ T₁ ×ˢ univ, energySource lam k f u F z ≤
      2 / lam * ((eLpNorm F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal ^ 2 *
        (volume.restrict (Ioo T₀ T₁ ×ˢ univ)).real V ^ (1 - 2 / (s : ℝ))) +
      2 * ((eLpNorm f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal *
        (volume.restrict (Ioo T₀ T₁ ×ˢ univ)).real V ^ (1 / 2 - 1 / (q : ℝ))) *
          √(∫ z in Ioo T₀ T₁ ×ˢ univ, max (u z - k) 0 ^ 2) := by
  have hwL : MemLp (fun z ↦ max (u z - k) 0) 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    (hu.posPart_sub_of_nonneg hk).memLp
  set μ := volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))))
  have : IsFiniteMeasure (μ.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hVf.lt_top⟩
  have hF2 : MemLp F 2 (μ.restrict V) := (hF.restrict V).mono_exponent (by exact_mod_cast hs)
  have hf2 : MemLp f 2 (μ.restrict V) := (hf.restrict V).mono_exponent (by exact_mod_cast hq)
  have hw2 := hwL.restrict V
  have hfa : MemLp (fun z ↦ |f z|) 2 (μ.restrict V) := hf2.abs
  have i1 : Integrable (fun z ↦ ‖F z‖ ^ 2) (μ.restrict V) := hF2.norm.integrable_sq
  have i2 : Integrable (fun z ↦ |f z| * max (u z - k) 0) (μ.restrict V) :=
    hf2.abs.integrable_mul hw2
  have h1 : ∫ z in V, energySource lam k f u F z ∂μ ≤
      ∫ z in V, (2 / lam * ‖F z‖ ^ 2 + 2 * (|f z| * max (u z - k) 0)) ∂μ := by
    refine integral_mono_of_nonneg (.of_forall fun z ↦ energySource_nonneg hlam z)
      ((i1.const_mul _).add (i2.const_mul _)) (.of_forall fun z ↦ ?_)
    unfold energySource
    beta_reduce
    gcongr
    exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) z
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    ← toReal_eLpNorm_two_sq hF2] at h1
  have h2 : ∫ z in V, |f z| * max (u z - k) 0 ∂μ ≤
      (eLpNorm f 2 (μ.restrict V)).toReal * √(∫ z, max (u z - k) 0 ^ 2 ∂μ) := by
    have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict V)
      Real.HolderConjugate.two_two (.of_forall fun z ↦ abs_nonneg (f z))
      (.of_forall fun z ↦ le_max_right (u z - k) 0) (by simpa using hfa) (by simpa using hw2)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h3
    refine h3.trans (mul_le_mul (le_of_eq ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      ENNReal.toReal_nonneg)
    · rw [Real.sqrt_eq_iff_mul_self_eq (integral_nonneg fun _ ↦ sq_nonneg _)
        ENNReal.toReal_nonneg, ← sq, toReal_eLpNorm_two_sq hf2]
      simp
    · exact setIntegral_le_integral hwL.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun z h ↦ hz z h]
  have h4 := toReal_eLpNorm_two_restrict_le hs hF hVf
  have h5 := toReal_eLpNorm_two_restrict_le hq hf hVf
  have h6 : ((eLpNorm F s μ).toReal * μ.real V ^ (1 / 2 - 1 / (s : ℝ))) ^ 2 =
      (eLpNorm F s μ).toReal ^ 2 * μ.real V ^ (1 - 2 / (s : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (μ.real V ^ _), ← Real.rpow_mul measureReal_nonneg]
    congr 2
    push_cast
    ring
  rw [← h6]
  refine h1.trans (add_le_add ?_ ?_)
  · have := pow_le_pow_left₀ ENNReal.toReal_nonneg h4 2
    gcongr
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) zero_le_two
    exact mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)

/-- **Chebyshev's inequality** for the truncations. -/
private theorem measure_superlevel (hu : MemLp u 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) {k h : ℝ}
    (hk : 0 ≤ k) (hkh : k < h) :
    volume.restrict (Ioo T₀ T₁ ×ˢ univ) {z | h < u z} ≠ ⊤ ∧
      (h - k) ^ 2 * (volume.restrict (Ioo T₀ T₁ ×ˢ univ)).real {z | h < u z} ≤
        ∫ z in Ioo T₀ T₁ ×ˢ univ, max (u z - k) 0 ^ 2 := by
  have hi : IntegrableOn (fun z ↦ max (u z - k) 0 ^ 2) (Ioo T₀ T₁ ×ˢ univ) := by
    refine hu.integrable_sq.mono ((((hu.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const)).pow 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total (u z) k with h4 | h4
    · rw [max_eq_right (sub_nonpos.2 h4), zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [max_eq_left (sub_nonneg.2 h4)]
      exact pow_le_pow_left₀ (sub_nonneg.2 h4) (sub_le_self _ hk) 2
  have hpos : 0 < (h - k) ^ 2 := pow_pos (sub_pos.2 hkh) 2
  have hsub : {z | h < u z} ⊆ {z | (h - k) ^ 2 ≤ max (u z - k) 0 ^ 2} := fun z (hz : h < u z) ↦
    pow_le_pow_left₀ (sub_pos.2 hkh).le (le_max_of_le_left (by linarith)) 2
  have hfin : volume.restrict (Ioo T₀ T₁ ×ˢ univ) {z | (h - k) ^ 2 ≤ max (u z - k) 0 ^ 2} ≠ ⊤ :=
    (Integrable.measure_ge_lt_top hi hpos).ne
  refine ⟨ne_top_of_le_ne_top hfin (measure_mono hsub), ?_⟩
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hpos.le).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun z ↦ sq_nonneg _) hi _)

/-- The volume of a ball in terms of the unit ball. -/
private theorem volume_real_ball (d : ℕ+) {r : ℝ} (hr : 0 < r) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r ^ (d : ℝ) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, Real.rpow_natCast, mul_comm,
    Measure.real]

/-- The energy estimate on a time interval of length `R²`, with constants depending on a bound `κ`
of `B R`. -/
private theorem IsWeakSubsolution.truncation_bounds_of_le {R κ : ℝ}
    (h : IsWeakSubsolution T₀ T₁ ⊤ A b f F u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b) (hR : 0 < R)
    (hTR : T₁ - T₀ = R ^ 2) (hκ : B * R ≤ κ)
    (hf : MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF : MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) (hi : HasInitialValue T₀ T₁ ⊤ u 0)
    (hk : 0 ≤ k) :
    (∀ᵐ t ∂volume.restrict (Ioo T₀ T₁), ∫ x, max (u (t, x) - k) 0 ^ 2 ≤
      Real.exp (2 * κ ^ 2 / lam) * ∫ z in Ioo T₀ T₁ ×ˢ univ, energySource lam k f u F z) ∧
      ∫ z in Ioo T₀ T₁ ×ˢ univ, ‖{z | k < u z}.indicator Du z‖ ^ 2 ≤
        (1 + 2 * κ ^ 2 / lam * Real.exp (2 * κ ^ 2 / lam)) *
          (∫ z in Ioo T₀ T₁ ×ˢ univ, energySource lam k f u F z) / lam := by
  have hlam := hA.lam_pos
  have hT : T₀ < T₁ := by
    have := pow_pos hR 2
    linarith
  have hG : 0 ≤ ∫ z in Ioo T₀ T₁ ×ˢ univ, energySource lam k f u F z :=
    integral_nonneg fun z ↦ energySource_nonneg hlam z
  have hc : 2 * B ^ 2 / lam * (T₁ - T₀) ≤ 2 * κ ^ 2 / lam := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hA.bound_nonneg hR.le) hκ 2
    rw [hTR, show 2 * B ^ 2 / lam * R ^ 2 = 2 * (B * R) ^ 2 / lam by ring]
    gcongr
  have hc0 : 0 ≤ 2 * B ^ 2 / lam * (T₁ - T₀) := by
    rw [hTR]
    positivity
  obtain ⟨h1, h2⟩ := h.truncation_bounds hT hA hf hF hi hk
  refine ⟨h1.mono fun t ht ↦ ht.trans ?_, ?_⟩
  · rw [mul_comm]
    gcongr
  · rw [le_div_iff₀ hlam, mul_comm]
    refine h2.trans ?_
    rw [mul_comm]
    gcongr

/-- The normalized estimate at a positive level. -/
private theorem IsWeakSubsolution.level_le {q s : ℝ≥0} (hq : 2 ≤ q) (hs : 2 ≤ s) {R κ N : ℝ}
    (h : IsWeakSubsolution T₀ T₁ ⊤ A b f F u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b) (hR : 0 < R)
    (hTR : T₁ - T₀ = R ^ 2) (hκ : B * R ≤ κ)
    (hf2 : MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF2 : MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hf : MemLp f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF : MemLp F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) (hi : HasInitialValue T₀ T₁ ⊤ u 0)
    (hN : 0 < N) (hNF : R ^ (1 - ((d : ℝ) + 2) / s) *
        (eLpNorm F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal ≤ N)
    (hNf : R ^ (2 - ((d : ℝ) + 2) / q) *
        (eLpNorm f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal ≤ N) (hk : 0 < k)
    (ha : (volume.restrict (Ioo T₀ T₁ ×ˢ univ)).real {z | k < u z} ≤ R ^ ((d : ℝ) + 2))
    {K₀ K₁ β : ℝ} (hK₀ : K₀ = Real.exp (2 * κ ^ 2 / lam))
    (hK₁ : K₁ = 1 + 2 * κ ^ 2 / lam * Real.exp (2 * κ ^ 2 / lam))
    (hβ : β = volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (∫ z in Ioo T₀ T₁ ×ˢ univ, max (u z - k) 0 ^ 2) / R ^ ((d : ℝ) + 2) ≤
      (4 * (2 * K₁ / lam + 2 * K₀ / β) / lam + 4 * (2 * K₁ / lam + 2 * K₀ / β) ^ 2) * N ^ 2 *
        ((volume.restrict (Ioo T₀ T₁ ×ˢ univ)).real {z | k < u z} / R ^ ((d : ℝ) + 2)) ^
          (1 + min (2 / ((d : ℝ) + 2) - 2 / (s : ℝ)) (4 / ((d : ℝ) + 2) - 2 / (q : ℝ))) := by
  have hlam := hA.lam_pos
  have hfin := (measure_superlevel h.1.memLp le_rfl hk).1
  obtain ⟨h1, h2⟩ := h.truncation_bounds_of_le hA hR hTR hκ hf2 hF2 hi hk.le
  rw [← hK₀] at h1
  rw [← hK₁] at h2
  have hV : NullMeasurableSet {z | k < u z} (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) :=
    nullMeasurableSet_lt aemeasurable_const h.1.memLp.aestronglyMeasurable.aemeasurable
  have hz (z) (hz : z ∉ {z | k < u z}) : max (u z - k) 0 = 0 :=
    max_eq_right (sub_nonpos.2 (not_lt.1 hz))
  refine level_step rfl (by exact_mod_cast d.pos) hlam (hK₀ ▸ Real.exp_pos _)
    (hK₁ ▸ by positivity) (hβ ▸ ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
      measure_ball_lt_top.ne) hR hN measureReal_nonneg ha
    (integral_nonneg fun z ↦ sq_nonneg _) (integral_nonneg fun z ↦ energySource_nonneg hlam z)
    (fun r hr ↦ ?_) (integral_energySource_le hq hs hlam h.1 hk.le hf hF hfin fun z h3 ↦ ?_)
    ENNReal.toReal_nonneg hNF hNf
  · have h3 := integral_sq_le_of_slices (h.1.posPart_sub_of_nonneg hk.le)
      (fun z ↦ le_max_right _ _) hz hV hfin h1 hr
    rw [volume_real_ball d hr, ← hβ] at h3
    exact h3.trans (add_le_add_left (mul_le_mul_of_nonneg_left h2 (by positivity)) _)
  · rw [energySource, indicator_of_notMem h3, hz z h3]
    simp

/-- **The bound by the data**: let `u` be a weak subsolution of
`∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` on `(T₀, T₁) × ℝᵈ`, `T₁ − T₀ = R²`, with initial value zero, and
let the data vanish outside a set of measure at most `m R^{d+2}`. If
`R^{1 − (d+2)/s} ‖F‖_{L^s} ≤ N` and `R^{2 − (d+2)/q} ‖f‖_{L^q} ≤ N`, then `u ≤ C N`. -/
theorem exists_ae_le_of_hasInitialValue_zero (d : ℕ+) {q s : ℝ≥0} (hq : 2 ≤ q)
    (hdq : (d : ℝ) + 2 < 2 * q) (hds : (d : ℝ) + 2 < s) {lam : ℝ} (hlam : 0 < lam) (κ m : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₀ T₁ : ℝ)
      (A : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (f u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (Du : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (Lam B R N : ℝ)
      (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))), IsWeakSubsolution T₀ T₁ ⊤ A b f F u Du →
      IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b → HasInitialValue T₀ T₁ ⊤ u 0 →
      0 < R → T₁ - T₀ = R ^ 2 → B * R ≤ κ → (∀ z ∉ Q, f z = 0 ∧ F z = 0) →
      volume.restrict (Ioo T₀ T₁ ×ˢ univ) Q ≤ ENNReal.ofReal (m * R ^ ((d : ℝ) + 2)) →
      MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) →
      MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) →
      MemLp f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) →
      MemLp F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ)) → 0 < N →
      R ^ (1 - ((d : ℝ) + 2) / s) *
        (eLpNorm F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal ≤ N →
      R ^ (2 - ((d : ℝ) + 2) / q) *
        (eLpNorm f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal ≤ N →
      ∀ᵐ z ∂volume.restrict (Ioo T₀ T₁ ×ˢ univ), u z ≤ C * N := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hs0 : (0 : ℝ) < s := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hs2 : 2 ≤ s := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  set c := 2 * κ ^ 2 / lam with hc
  have hc0 : 0 ≤ c := by positivity
  set K₀ := Real.exp c with hK₀
  set K₁ := 1 + c * Real.exp c with hK₁
  have hK₀0 : 0 < K₀ := Real.exp_pos _
  have hK₁0 : 0 < K₁ := by positivity
  set β := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hβ
  have hβ0 : 0 < β := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set D := (d : ℝ) + 2 with hD
  set ε := min (2 / D - 2 / (s : ℝ)) (4 / D - 2 / (q : ℝ)) with hε
  have hε0 : 0 < ε := by
    refine lt_min (sub_pos.2 (div_lt_div_of_pos_left two_pos (by positivity) hds)) (sub_pos.2 ?_)
    rw [div_lt_div_iff₀ hq0 (by positivity)]
    linarith
  set C₃ := 4 * K₀ / lam * (max m 0) ^ (1 - 2 / (s : ℝ)) +
    4 * (K₀ * (max m 0) ^ (1 / 2 - 1 / (q : ℝ))) ^ 2 with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  obtain ⟨L, hL, hlev⟩ := exists_level_eq_zero (ε := ε) (C₃ := C₃ + 1)
    (C₂ := 4 * (2 * K₁ / lam + 2 * K₀ / β) / lam + 4 * (2 * K₁ / lam + 2 * K₀ / β) ^ 2)
    (by positivity) (by positivity) hε0
  refine ⟨2 * L, by positivity, fun T₀ T₁ A b F f u Du Lam B R N Q h hA hi hR hTR hκ hQ hQm hf2 hF2
    hf hF hN hNF hNf ↦ ?_⟩
  have hlt : T₀ < T₁ := by
    have := pow_pos hR 2
    linarith
  have hρ : 0 < R ^ D := by positivity
  set μ := volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))))
  have hL2 : 0 < L * N := mul_pos hL hN
  have key := hlev N (fun k ↦ μ.real {z | k < u z} / R ^ D)
    (fun k ↦ (∫ z, max (u z - k) 0 ^ 2 ∂μ) / R ^ D) hN (fun k _ ↦ by positivity)
    (fun k h' hk hkh ↦ ?_) ?_ (fun k h' hk hkh ↦ ?_) fun k hk hk1 ↦ ?_
  · have h1 : μ {z | 2 * (L * N) < u z} = 0 := by
      have h2 := (div_eq_zero_iff.1 key).resolve_right hρ.ne'
      exact (measureReal_eq_zero_iff
        (measure_superlevel h.1.memLp le_rfl (by positivity)).1).1 h2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with z hz
    rw [mul_assoc]
    exact not_lt.1 hz
  · have hsub : {z | h' < u z} ⊆ {z | k < u z} := fun z (hz : h' < u z) ↦ hkh.trans_lt hz
    beta_reduce
    exact div_le_div_of_nonneg_right
      (measureReal_mono hsub (measure_superlevel h.1.memLp le_rfl hk).1) hρ.le
  · have hQf : μ Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQm
    have hQa : μ.real Q ≤ max m 0 * R ^ D :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (hQm.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left m 0) hρ.le))))
    have hi1 : IntegrableOn (fun z ↦ max (u z - 0) 0 ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
      (h.1.posPart_sub_of_nonneg le_rfl).memLp.integrable_sq
    have hY : ∫ z, max (u z - 0) 0 ^ 2 ∂μ ≤ R ^ 2 * (K₀ * ∫ z, energySource lam 0 f u F z ∂μ) := by
      rw [(setIntegral_prod_univ hi1).2]
      have h1 := integral_mono_ae (setIntegral_prod_univ hi1).1 (integrable_const _)
        (h.truncation_bounds_of_le hA hR hTR hκ hf2 hF2 hi le_rfl).1
      rwa [setIntegral_const, Real.volume_real_Ioo_of_le hlt.le, hTR, smul_eq_mul] at h1
    have h1 : (∫ z, max (u z - 0) 0 ^ 2 ∂μ) / R ^ D ≤ C₃ * N ^ 2 := by
      refine level_zero hlam hK₀0 hR hN measureReal_nonneg hQa ?_ ?_
        (integral_nonneg fun z ↦ sq_nonneg _) hY
        (integral_energySource_le hq hs2 hlam h.1 le_rfl hf hF hQf fun z hz ↦ ?_)
        ENNReal.toReal_nonneg hNF hNf
      · rw [sub_nonneg, div_le_one hs0]
        exact_mod_cast hs2
      · exact sub_nonneg.2 (one_div_le_one_div_of_le two_pos (by exact_mod_cast hq))
      · simp [energySource, hQ z hz, indicator_apply]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · beta_reduce
    rw [mul_div_assoc']
    gcongr
    exact (measure_superlevel h.1.memLp hk hkh).2
  · exact h.level_le hq hs2 hA hR hTR hκ hf2 hF2 hf hF hi hN hNF hNf hk ((div_le_one hρ).1 hk1)
      hK₀ hK₁ hβ

end EllipticRegularity.Parabolic

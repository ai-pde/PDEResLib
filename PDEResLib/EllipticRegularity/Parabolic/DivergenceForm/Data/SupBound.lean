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
  obtain ⟨C', hC', h⟩ := exists_eq_zero_of_level_radius_of_le hC₂ le_rfl two_pos hε
  set L := 1 + C₃ + C'
  have hL : 0 < L := by positivity
  refine ⟨L, hL, fun N θ Z hN h0 hanti hZ0 hcheb hrec ↦ ?_⟩
  have hpos (k : ℝ) : 0 < N * max k L := mul_pos hN (hL.trans_le (le_max_right _ _))
  have hθ1 : θ (N * L) ≤ 1 := by
    have h1 := (hcheb 0 (N * L) le_rfl (by positivity)).trans hZ0
    have h2 : N ^ 2 * L ^ 2 * θ (N * L) ≤ N ^ 2 * L ^ 2 * 1 := by
      have : C₃ ≤ L ^ 2 := by nlinarith
      nlinarith [sq_nonneg N]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have key := h (fun k _ ↦ θ (N * max k L)) L 1 L one_pos hL (fun k _ ↦ h0 _ (hpos k))
    (fun _ k k' hk ↦ hanti _ _ (hpos k) (by gcongr)) (fun _ _ _ _ ↦ le_rfl)
    (fun k k' _ _ hk hkk' _ _ _ _ ↦ ?_) ?_
  · rw [max_eq_left (by linarith)] at key
    convert key using 2
    ring
  · have hk0 : 0 < N * k := mul_pos hN (hL.trans_le hk)
    have h1 := (hcheb _ _ hk0.le (mul_lt_mul_of_pos_left hkk' hN)).trans
      (hrec _ hk0 ((hanti _ _ (by positivity) (by gcongr)).trans hθ1))
    have h2 : 0 < (k' - k) ^ 2 := pow_pos (sub_pos.2 hkk') 2
    simp only [max_eq_left hk, max_eq_left (hk.trans hkk'.le), neg_zero, Real.rpow_zero, mul_one]
    rw [Real.rpow_neg (sub_pos.2 hkk').le, Real.rpow_two, mul_right_comm, ← div_eq_mul_inv,
      le_div_iff₀ h2]
    refine le_of_mul_le_mul_left ?_ (pow_pos hN 2)
    linear_combination h1
  · have := Real.rpow_le_one (h0 _ (hpos L)) (by simpa using hθ1) (by positivity : 0 ≤ ε / 2)
    simp only [Real.one_rpow, mul_one]
    nlinarith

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

/-- The normalized square integral from a bound of `Y` by `G` with a factor `τ` and the bound of
the source `G` by the data: absorption of `√Y` in the scaled quantities, where `a` is the measure of
the support. -/
private theorem absorb_rescaled {D s q lam C τ R N x y a Y G : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (hτ : 0 ≤ τ) (hR : 0 < R) (ha : 0 ≤ a) (hY0 : 0 ≤ Y) (hY : Y ≤ C * (R ^ 2 * τ) * G)
    (hG : G ≤ 2 / lam * (x ^ 2 * a ^ (1 - 2 / s)) + 2 * (y * a ^ (1 / 2 - 1 / q)) * √Y)
    (hx0 : 0 ≤ x) (hx : R ^ (1 - D / s) * x ≤ N) (hy : R ^ (2 - D / q) * y ≤ N) :
    Y / R ^ D ≤ 4 * C / lam * N ^ 2 * (τ * (a / R ^ D) ^ (1 - 2 / s)) +
      4 * C ^ 2 * N ^ 2 * (τ * (a / R ^ D) ^ (1 / 2 - 1 / q)) ^ 2 := by
  have hρ : 0 < R ^ D := by positivity
  set θ := a / R ^ D with hθ
  have hθ0 : 0 ≤ θ := by positivity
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
  have h4 : G ≤ R ^ D * R ^ (-2 : ℝ) * (2 / lam * N ^ 2 * θ ^ (1 - 2 / s) +
      2 * (N * θ ^ (1 / 2 - 1 / q)) * √Z) := by
    refine hG.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 zero_le_two)
        (Real.sqrt_nonneg Y))).trans (le_of_eq ?_))
    rw [hYZ]
    linear_combination (2 * N * R ^ (-2 : ℝ) * θ ^ (1 / 2 - 1 / q) * √Z) * Real.mul_self_sqrt hρ.le
  have h5 : Z ≤ 2 * C / lam * N ^ 2 * (τ * θ ^ (1 - 2 / s)) +
      2 * (C * N * (τ * θ ^ (1 / 2 - 1 / q))) * √Z := by
    rw [hZ, div_le_iff₀ hρ, ← hZ]
    refine (hY.trans (mul_le_mul_of_nonneg_left h4 (by positivity))).trans (le_of_eq ?_)
    linear_combination (C * τ * R ^ D * (2 / lam * N ^ 2 * θ ^ (1 - 2 / s) +
      2 * (N * θ ^ (1 / 2 - 1 / q)) * √Z)) * hR2
  exact (le_of_le_add_mul_sqrt (by positivity) h5).trans_eq (by ring)

/-- The normalized estimate of one level, with the choice of the radius in Nash's inequality. -/
private theorem level_step {D δ s q lam K₀ K₁ β R N x y a Y G : ℝ} (hD : D = δ + 2) (hδ : 0 < δ)
    (hlam : 0 < lam) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁) (hβ : 0 < β) (hR : 0 < R) (hN : 0 < N)
    (ha : 0 ≤ a) (ha1 : a ≤ R ^ D) (hY0 : 0 ≤ Y)
    (hY : ∀ r, 0 < r → Y ≤ 2 * r ^ 2 * (K₁ * G / lam) + 2 * a / (β * r ^ δ) * (K₀ * G))
    (hG : G ≤ 2 / lam * (x ^ 2 * a ^ (1 - 2 / s)) + 2 * (y * a ^ (1 / 2 - 1 / q)) * √Y)
    (hx0 : 0 ≤ x) (hx : R ^ (1 - D / s) * x ≤ N) (hy : R ^ (2 - D / q) * y ≤ N) :
    Y / R ^ D ≤ (4 * (2 * K₁ / lam + 2 * K₀ / β) / lam + 4 * (2 * K₁ / lam + 2 * K₀ / β) ^ 2) *
      N ^ 2 * (a / R ^ D) ^ (1 + min (2 / D - 2 / s) (4 / D - 2 / q)) := by
  set C := 2 * K₁ / lam + 2 * K₀ / β with hC
  have hD0 : 0 < D := by linarith
  have hρ : 0 < R ^ D := by positivity
  rcases ha.eq_or_lt with rfl | ha0
  · have hc : Continuous fun r : ℝ ↦ 2 * r ^ 2 * (K₁ * G / lam) := by fun_prop
    have h1 : Y ≤ 2 * 0 ^ 2 * (K₁ * G / lam) :=
      ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        (eventually_mem_nhdsWithin.mono fun r hr ↦ by simpa using hY r hr)
    rw [le_antisymm (by simpa using h1) hY0, zero_div]
    positivity
  have hθ0 : 0 < a / R ^ D := by positivity
  have hθ1 : a / R ^ D ≤ 1 := (div_le_one hρ).2 ha1
  have h1 : Y ≤ C * (R ^ 2 * (a / R ^ D) ^ (2 / D)) * G := by
    have haθ : a = R ^ D * (a / R ^ D) := by rw [mul_div_cancel₀ _ hρ.ne']
    set θ := a / R ^ D
    refine (hY (R * θ ^ (1 / D)) (by positivity)).trans (le_of_eq ?_)
    have e1 : (R * θ ^ (1 / D)) ^ 2 = R ^ 2 * θ ^ (2 / D) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hθ0.le, Nat.cast_ofNat, one_div_mul_eq_div]
    have e2 : a = R ^ 2 * θ ^ (2 / D) * (R * θ ^ (1 / D)) ^ δ := by
      rw [← e1, ← Real.rpow_natCast, ← Real.rpow_add (by positivity), Nat.cast_ofNat, add_comm,
        ← hD, Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul hθ0.le,
        one_div_mul_cancel hD0.ne', Real.rpow_one, ← haθ]
    have h0 : 0 < (R * θ ^ (1 / D)) ^ δ := by positivity
    rw [e1]
    nth_rw 1 [e2]
    rw [hC]
    field_simp
  refine (absorb_rescaled hlam (by positivity) (by positivity) hR ha hY0 h1 hG hx0 hx hy).trans ?_
  set θ := a / R ^ D
  set ε := min (2 / D - 2 / s) (4 / D - 2 / q)
  have h7 : θ ^ (2 / D) * θ ^ (1 - 2 / s) ≤ θ ^ (1 + ε) := by
    rw [← Real.rpow_add hθ0]
    exact Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1
      (by linarith [min_le_left (2 / D - 2 / s) (4 / D - 2 / q)])
  have h8 : (θ ^ (2 / D) * θ ^ (1 / 2 - 1 / q)) ^ 2 ≤ θ ^ (1 + ε) := by
    rw [← Real.rpow_add hθ0, ← Real.rpow_mul_natCast hθ0.le, Nat.cast_ofNat]
    refine Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 ?_
    have := min_le_right (2 / D - 2 / s) (4 / D - 2 / q)
    linear_combination this
  calc _ ≤ 4 * C / lam * N ^ 2 * θ ^ (1 + ε) + 4 * C ^ 2 * N ^ 2 * θ ^ (1 + ε) := by gcongr
    _ = _ := by ring

/-- The normalized estimate at the level zero. -/
private theorem level_zero {D s q lam K₀ R N x y a Y G m : ℝ} (hlam : 0 < lam) (hK₀ : 0 < K₀)
    (hR : 0 < R) (hN : 0 < N) (ha : 0 ≤ a) (ham : a ≤ m * R ^ D) (hs : 0 ≤ 1 - 2 / s)
    (hq : 0 ≤ 1 / 2 - 1 / q) (hY0 : 0 ≤ Y) (hY : Y ≤ R ^ 2 * (K₀ * G))
    (hG : G ≤ 2 / lam * (x ^ 2 * a ^ (1 - 2 / s)) + 2 * (y * a ^ (1 / 2 - 1 / q)) * √Y)
    (hx0 : 0 ≤ x) (hx : R ^ (1 - D / s) * x ≤ N) (hy : R ^ (2 - D / q) * y ≤ N) :
    Y / R ^ D ≤ (4 * K₀ / lam * m ^ (1 - 2 / s) + 4 * (K₀ * m ^ (1 / 2 - 1 / q)) ^ 2) * N ^ 2 := by
  have hρ : 0 < R ^ D := by positivity
  have hθ1 : a / R ^ D ≤ m := (div_le_iff₀ hρ).2 ham
  calc _ ≤ _ := absorb_rescaled (τ := 1) hlam hK₀.le zero_le_one hR ha hY0
        (hY.trans_eq (by ring)) hG hx0 hx hy
    _ ≤ 4 * K₀ / lam * N ^ 2 * (1 * m ^ (1 - 2 / s)) +
        4 * K₀ ^ 2 * N ^ 2 * (1 * m ^ (1 / 2 - 1 / q)) ^ 2 := by gcongr
    _ = _ := by ring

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
  have hχ : MemLp (V.indicator fun _ ↦ (1 : ℝ)) 2 volume :=
    (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).2 (by simpa only [hχs] using hV)
  have hgχ (x) : V.indicator (fun _ ↦ (1 : ℝ)) x * g x = g x := by
    by_cases hx : x ∈ V <;> simp [hx, hgV]
  have hg1 : Integrable g := (hχ.integrable_mul hg2).congr (.of_forall hgχ)
  have hI : 0 ≤ ∫ x, g x := integral_nonneg hg0
  have e1 : (eLpNorm g 1 volume).toReal = ∫ x, g x := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg1.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hg1.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (hg0 x))
  have hcs : (∫ x, g x) ^ 2 ≤ (∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x) * ∫ x, g x ^ 2 := by
    have h1 := L2Convergence.abs_integral_mul_le hχ hg2
    simp only [hgχ, abs_of_nonneg hI] at h1
    rw [← integral_congr_ae (.of_forall hχs), L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two hχ,
      L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two hg2, ← mul_pow]
    exact pow_le_pow_left₀ hI h1 2
  set v := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) with hvdef
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have h1 : (eLpNorm g 2 volume).toReal ≤
      r * (eLpNorm (weakFDeriv volume ⊤ g) 2 volume).toReal + v ^ (-(1 / 2) : ℝ) * ∫ x, g x := by
    have h := eLpNorm_two_le_mul_add hg hr
    rw [← ofReal_measureReal measure_ball_lt_top.ne, ← hvdef, ENNReal.ofReal_rpow_of_pos hv,
      ← ENNReal.ofReal_toReal hD2.eLpNorm_ne_top,
      ← ENNReal.ofReal_toReal (memLp_one_iff_integrable.2 hg1).eLpNorm_ne_top, e1,
      ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have e3 : ∫ x, ‖Dg x‖ ^ 2 = (eLpNorm (weakFDeriv volume ⊤ g) 2 volume).toReal ^ 2 := by
    rw [toReal_eLpNorm_two_sq hD2]
    exact integral_congr_ae (hDg.mono fun x hx ↦ by simp only [hx])
  have e4 : (v ^ (-(1 / 2) : ℝ)) ^ 2 = v⁻¹ := by
    rw [← Real.rpow_mul_natCast hv.le, ← Real.rpow_neg_one]
    norm_num
  calc ∫ x, g x ^ 2 = (eLpNorm g 2 volume).toReal ^ 2 :=
        L2Convergence.integral_sq_eq_sq_toReal_eLpNorm_two hg2
    _ ≤ 2 * ((r * (eLpNorm (weakFDeriv volume ⊤ g) 2 volume).toReal) ^ 2 +
        (v ^ (-(1 / 2) : ℝ) * ∫ x, g x) ^ 2) :=
      (pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2).trans add_sq_le
    _ = 2 * r ^ 2 * (∫ x, ‖Dg x‖ ^ 2) + 2 * (v⁻¹ * (∫ x, g x) ^ 2) := by
      rw [mul_pow, mul_pow, e4, e3]
      ring
    _ ≤ 2 * r ^ 2 * (∫ x, ‖Dg x‖ ^ 2) +
        2 * (v⁻¹ * ((∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x) * ∫ x, g x ^ 2)) := by gcongr
    _ = _ := by ring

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
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hg.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg he hV))
    (h1.trans (mul_le_mul_left (eLpNorm_mono_measure g Measure.restrict_le_self) _))
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h2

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
  have h2 : ∫ z in V, |f z| * max (u z - k) 0 ∂μ ≤
      (eLpNorm f 2 (μ.restrict V)).toReal * √(∫ z, max (u z - k) 0 ^ 2 ∂μ) := by
    have h3 := L2Convergence.integral_abs_mul_le hf2 hw2
    simp only [abs_of_nonneg (le_max_right _ (0 : ℝ)),
      L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hw2, Real.norm_eq_abs] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (setIntegral_le_integral
      hwL.integrable_sq (.of_forall fun _ ↦ sq_nonneg _))) ENNReal.toReal_nonneg)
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
    refine hu.integrable_sq.mono' ((((hu.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const)).pow 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact posPart_sub_sq_le hk _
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
    (hK₁ ▸ by positivity) (hβ ▸ volume_real_ball_pos d) hR hN measureReal_nonneg ha
    (integral_nonneg fun z ↦ sq_nonneg _) (fun r hr ↦ ?_)
    (integral_energySource_le hq hs hlam h.1 hk.le hf hF hfin fun z h3 ↦ ?_)
    ENNReal.toReal_nonneg hNF hNf
  · have h3 := integral_sq_le_of_slices (h.1.posPart_sub_of_nonneg hk.le)
      (fun z ↦ le_max_right _ _) hz hV hfin h1 hr
    rw [volume_real_ball d hr, ← hβ] at h3
    exact h3.trans (add_le_add_left (mul_le_mul_of_nonneg_left h2 (by positivity)) _)
  · rw [energySource, indicator_of_notMem h3, hz z h3]
    simp

/-- The normalized estimate at the level zero, for data that vanishes outside `Q`. -/
private theorem IsWeakSubsolution.level_zero_le {q s : ℝ≥0} (hq : 2 ≤ q) (hs : 2 ≤ s)
    {R κ N m : ℝ} (h : IsWeakSubsolution T₀ T₁ ⊤ A b f F u Du)
    (hA : IsEllipticCoeff (timeCylinder T₀ T₁ ⊤) lam Lam B A b) (hR : 0 < R)
    (hTR : T₁ - T₀ = R ^ 2) (hκ : B * R ≤ κ)
    (hf2 : MemLp f 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF2 : MemLp F 2 (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hf : MemLp f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ)))
    (hF : MemLp F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ))) (hi : HasInitialValue T₀ T₁ ⊤ u 0)
    (hN : 0 < N) (hNF : R ^ (1 - ((d : ℝ) + 2) / s) *
        (eLpNorm F s (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal ≤ N)
    (hNf : R ^ (2 - ((d : ℝ) + 2) / q) *
        (eLpNorm f q (volume.restrict (Ioo T₀ T₁ ×ˢ univ))).toReal ≤ N)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hQ : ∀ z ∉ Q, f z = 0 ∧ F z = 0)
    (hQm : volume.restrict (Ioo T₀ T₁ ×ˢ univ) Q ≤ ENNReal.ofReal (m * R ^ ((d : ℝ) + 2))) :
    (∫ z in Ioo T₀ T₁ ×ˢ univ, max (u z - 0) 0 ^ 2) / R ^ ((d : ℝ) + 2) ≤
      (4 * Real.exp (2 * κ ^ 2 / lam) / lam * (max m 0) ^ (1 - 2 / (s : ℝ)) +
        4 * (Real.exp (2 * κ ^ 2 / lam) * (max m 0) ^ (1 / 2 - 1 / (q : ℝ))) ^ 2) * N ^ 2 := by
  have hlt : T₀ < T₁ := sub_pos.1 (hTR ▸ pow_pos hR 2)
  have hi1 : IntegrableOn (fun z ↦ max (u z - 0) 0 ^ 2) (Ioo T₀ T₁ ×ˢ univ) :=
    (h.1.posPart_sub_of_nonneg le_rfl).memLp.integrable_sq
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  refine level_zero hA.lam_pos (Real.exp_pos _) hR hN measureReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (hQm.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left m 0) (by positivity)))))
    (sub_nonneg.2 ((div_le_one (by linarith)).2 hs'))
    (sub_nonneg.2 (one_div_le_one_div_of_le two_pos (by exact_mod_cast hq)))
    (integral_nonneg fun z ↦ sq_nonneg _) ?_
    (integral_energySource_le hq hs hA.lam_pos h.1 le_rfl hf hF
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQm) fun z hz ↦ ?_)
    ENNReal.toReal_nonneg hNF hNf
  · rw [(setIntegral_prod_univ hi1).2]
    have h1 := integral_mono_ae (setIntegral_prod_univ hi1).1 (integrable_const _)
      (h.truncation_bounds_of_le hA hR hTR hκ hf2 hF2 hi le_rfl).1
    rwa [setIntegral_const, Real.volume_real_Ioo_of_le hlt.le, hTR, smul_eq_mul] at h1
  · simp [energySource, hQ z hz, indicator_apply]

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
  have hq0 : (0 : ℝ) < q := by linarith
  have hs2 : 2 ≤ s := by exact_mod_cast (by linarith : (2 : ℝ) ≤ s)
  set K₀ := Real.exp (2 * κ ^ 2 / lam) with hK₀
  set K₁ := 1 + 2 * κ ^ 2 / lam * K₀ with hK₁
  have hK₀0 : 0 < K₀ := Real.exp_pos _
  have hK₁0 : 0 < K₁ := by positivity
  set β := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hβ
  have hβ0 : 0 < β := volume_real_ball_pos d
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
  have hρ : 0 < R ^ D := by positivity
  set μ := volume.restrict (Ioo T₀ T₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))))
  have hfin {k : ℝ} (hk : 0 < k) := (measure_superlevel h.1.memLp le_rfl hk).1
  have key := hlev N (fun k ↦ μ.real {z | k < u z} / R ^ D)
    (fun k ↦ (∫ z, max (u z - k) 0 ^ 2 ∂μ) / R ^ D) hN (fun k _ ↦ by positivity)
    (fun k h' hk hkh ↦ div_le_div_of_nonneg_right
      (measureReal_mono (fun z (hz : h' < u z) ↦ hkh.trans_lt hz) (hfin hk)) hρ.le)
    ((h.level_zero_le hq hs2 hA hR hTR hκ hf2 hF2 hf hF hi hN hNF hNf hQ hQm).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))
    (fun k h' hk hkh ↦ ?_) fun k hk hk1 ↦ h.level_le hq hs2 hA hR hTR hκ hf2 hF2 hf hF hi hN hNF
      hNf hk ((div_le_one hρ).1 hk1) hK₀ hK₁ hβ
  · have h1 : μ {z | 2 * (L * N) < u z} = 0 := (measureReal_eq_zero_iff (hfin (by positivity))).1
      ((div_eq_zero_iff.1 key).resolve_right hρ.ne')
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with z hz
    rw [mul_assoc]
    exact not_lt.1 hz
  · beta_reduce
    rw [mul_div_assoc']
    gcongr
    exact (measure_superlevel h.1.memLp hk hkh).2

end EllipticRegularity.Parabolic

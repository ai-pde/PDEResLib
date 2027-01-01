import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.HolderProof

/-!
# Krylov–Safonov theory for nonlocal extremal operators

Caffarelli–Silvestre (CPAM 2009), uniformly in the order `σ ∈ [σ₀, 2)`:

* `exists_apply_le_mul_apply_add_of_isNonlocalPucci` — **Harnack inequality** (Thm 10.1): for
  `u ≥ 0` in `ℝᵈ` with
  `𝓜⁻_σ u ≤ C₀` and `𝓜⁺_σ u ≥ −C₀` in `B_1`, `u(x) ≤ C (u(0) + C₀)` for `x ∈ B_{1/2}`;
* `holder_isNonlocalPucci` — **interior Hölder estimate** (Thm 11.1): for `|u| ≤ M` in `ℝᵈ` with
  `𝓜⁺_σ u ≥ −C₀`, `𝓜⁻_σ u ≤ C₀` in `B_1`, `|u(x) − u(y)| ≤ C |x − y|^α (M + C₀)` in `B_{1/2}`.

`α, C` depend only on `d, λ, Λ, σ₀` (the hypothesis `σ₀ < 2` is not needed). Proof:

* `Operator.lean`, `Radial.lean`: calculus of `𝓜^±_σ` (invariances, Taylor bound, integrability,
  the junk lemma, the truncation lemma `IsNonlocalPucciSuper.max_zero`, radial integrals);
* `Barrier.lean`, `NonlocalABP.lean`: the barrier and the nonlocal ABP / basic measure estimate;
* `PointEstimate.lean`: the dyadic point estimate and the `L^ε` lemma (engine
  `measure_gt_le_rpow` of `Foundations/Mechanisms/Harnack.lean`), scaled to balls;
* `Tail.lean`, `HarnackProof.lean`: the tail at a touching point and the core Harnack estimate
  (CS Thm 10.1); here: the local Harnack inequality and a Harnack chain;
* `HolderProof.lean`: measure-to-pointwise with tails and the oscillation iteration (CS Lemma 11.2);
  here: rescaling to `B_{1/2}(x)`.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), §§10–11.
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The Harnack inequality -/

variable (d) in
/-- **Local Harnack inequality**: if the inequalities hold in `B_ρ(z)` (`ρ ≤ 1`), then
`u ≤ H (u(z) + C₀)` on `B_{ρ R₀/2}(z)`. -/
theorem exists_apply_add_smul_le_mul_apply_add_of_isNonlocalPucci (hd : 0 < d) {lam Lam σ₀ : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ R₀ H : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 2 ∧ 0 ≤ H ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ (C₀ : ℝ) (u : E → ℝ) (z : E) (ρ : ℝ), 0 ≤ C₀ → 0 < ρ → ρ ≤ 1 →
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -C₀) (ball z ρ) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball z ρ) u → (∀ x, 0 ≤ u x) →
      ∀ y ∈ ball (0 : E) (R₀ / 2), u (z + ρ • y) ≤ H * (u z + C₀) := by
  obtain ⟨R₀, T₀, γ, hR₀, hR₀1, hT₀, hγ, hcore⟩ :=
    exists_mul_rpow_le_of_isNonlocalPucci d hd hl hlL hσ₀
  refine ⟨R₀, T₀ * (R₀ / 2) ^ (-γ), hR₀, hR₀1, by positivity,
    fun σ hσ hσ2 C₀ u z ρ hC₀ hρ hρ1 hsub hsup hu0 y hy ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hρσ : ρ ^ σ ≤ 1 := Real.rpow_le_one hρ.le hρ1 hσ0.le
  rw [mem_ball_zero_iff] at hy
  have hz := hu0 z
  -- the core estimate for `η⁻¹ u(z + ρ ·)`, for every `η > u(z) + C₀`
  have key (η : ℝ) (hηz : u z + C₀ < η) :
      u (z + ρ • y) ≤ T₀ * (R₀ / 2) ^ (-γ) * η := by
    have hη : 0 < η := by linarith
    have hball : ball z (ρ * 1) ⊆ ball z ρ := by rw [mul_one]
    have hc := hcore σ hσ hσ2 (η⁻¹ * (ρ ^ σ * C₀)) (fun y ↦ η⁻¹ * u (z + ρ • y)) (by positivity)
      (by rw [inv_mul_le_one₀ hη]; exact (mul_le_of_le_one_left hC₀ hρσ).trans (by linarith))
      (hsub.const_mul_comp_affine hσ0.le hρ (inv_pos.2 hη) hball le_rfl)
      (hsup.const_mul_comp_affine hσ0.le hρ (inv_pos.2 hη) hball le_rfl)
      (fun x ↦ mul_nonneg (inv_nonneg.2 hη.le) (hu0 _))
      (by rw [smul_zero, add_zero, inv_mul_le_one₀ hη]; linarith) y
      (by rw [mem_closedBall_zero_iff]; linarith)
    rw [mul_assoc, inv_mul_le_iff₀ hη] at hc
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity), mul_comm T₀]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hu0 _)) hc
    exact Real.rpow_le_rpow (by positivity) (by linarith) hγ.le
  exact ge_of_tendsto ((continuous_const_mul (T₀ * (R₀ / 2) ^ (-γ))).continuousWithinAt
    (s := Set.Ioi (u z + C₀))) (eventually_mem_nhdsWithin.mono key)

variable (d) in
/-- **Nonlocal Harnack inequality**, uniform as `σ → 2`. -/
theorem exists_apply_le_mul_apply_add_of_isNonlocalPucci (hd : 0 < d) {lam Lam σ₀ : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (C₀ : ℝ) (u : E → ℝ), 0 ≤ C₀ →
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -C₀) (ball 0 1) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball 0 1) u → (∀ x, 0 ≤ u x) →
      ∀ x ∈ ball (0 : E) (1 / 2), u x ≤ C * (u 0 + C₀) := by
  obtain ⟨R₀, H, hR₀, hR₀1, hH, hloc⟩ :=
    exists_apply_add_smul_le_mul_apply_add_of_isNonlocalPucci d hd hl hlL hσ₀
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / R₀)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  rw [div_lt_iff₀ hR₀] at hN
  refine ⟨(H + 1) ^ N, by positivity, fun σ hσ hσ2 C₀ u hC₀ hsub hsup hu0 x hx ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx
  have hind (j : ℕ) (hj : j ≤ N) : u (((j : ℝ) / N) • x) + C₀ ≤ (H + 1) ^ j * (u 0 + C₀) := by
    induction j with
    | zero => simp
    | succ j ih =>
      set z : E := ((j : ℝ) / N) • x
      have hz : ‖z‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_left (norm_nonneg x) ((div_le_one hN0).2
          (by exact_mod_cast (Nat.le_succ j).trans hj))).trans hx.le
      have hball : ball z (1 / 2) ⊆ ball (0 : E) 1 := ball_subset_ball' (by
        rw [dist_zero_right]; linarith)
      have h := hloc σ hσ hσ2 C₀ u z (1 / 2) hC₀ (by norm_num) (by norm_num)
        (hsub.mono hball fun _ _ ↦ le_rfl) (hsup.mono hball fun _ _ ↦ le_rfl) hu0
        ((2 / (N : ℝ)) • x) (by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_eq_mul_div, div_lt_iff₀ hN0]
          linarith)
      rw [show z + (1 / 2 : ℝ) • (2 / (N : ℝ)) • x = (((j + 1 : ℕ) : ℝ) / N) • x by
        rw [smul_smul, ← add_smul]; congr 1; push_cast; ring] at h
      calc u ((((j + 1 : ℕ) : ℝ) / N) • x) + C₀ ≤ (H + 1) * (u z + C₀) := by linarith [hu0 z]
        _ ≤ (H + 1) * ((H + 1) ^ j * (u 0 + C₀)) := by gcongr; exact ih (by omega)
        _ = (H + 1) ^ (j + 1) * (u 0 + C₀) := by ring
  have := hind N le_rfl
  rw [div_self hN0.ne', one_smul] at this
  linarith

variable (d) in
/-- **Nonlocal interior Hölder estimate**, uniform as `σ → 2`. -/
theorem holder_isNonlocalPucci (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (C₀ M : ℝ) (u : E → ℝ), 0 ≤ C₀ →
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -C₀) (ball 0 1) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball 0 1) u → (∀ x, |u x| ≤ M) →
      ∀ x ∈ ball (0 : E) (1 / 2), ∀ y ∈ ball (0 : E) (1 / 2),
        |u x - u y| ≤ C * dist x y ^ α * (M + C₀) := by
  obtain ⟨α, C₁, ε₄, hα, hC₁, hε₄, h0⟩ := holder_at_zero d hd hl hlL hσ₀
  set D : ℝ := max 1 (1 / ε₄)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDε : 1 ≤ ε₄ * D := by rw [← div_le_iff₀' hε₄]; exact le_max_right _ _
  refine ⟨α, 2 * 2 ^ α * max (C₁ * D) 1, hα, by positivity,
    fun σ hσ hσ2 C₀ M u hC₀ hsub hsup hM x hx y hy ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [mem_ball_zero_iff] at hx hy
  -- far apart: the trivial bound
  by_cases hfar : 1 / 2 ≤ dist x y
  · have h1 : 1 ≤ 2 ^ α * dist x y ^ α := by
      rw [← Real.mul_rpow two_pos.le dist_nonneg]; exact Real.one_le_rpow (by linarith) hα.le
    calc |u x - u y| ≤ 2 * 1 * 1 * (M + C₀) := by linarith [abs_sub (u x) (u y), hM x, hM y]
      _ ≤ 2 * (2 ^ α * dist x y ^ α) * max (C₁ * D) 1 * (M + C₀) := by
          gcongr; exact le_max_right _ _
      _ = _ := by ring
  rw [not_le] at hfar
  -- close: rescale `B_{1/2}(x)` to `B_1`
  rcases (by positivity : 0 ≤ M + C₀).eq_or_lt with hA | hA
  · have hu0 (z : E) : u z = 0 := abs_nonpos_iff.1 ((hM z).trans (by linarith))
    rw [hu0, hu0, sub_zero, abs_zero]
    positivity
  set κ : ℝ := (2 * (D * (M + C₀)))⁻¹
  have hκ : 0 < κ := by positivity
  have hball : ball x (1 / 2 * 1) ⊆ ball (0 : E) 1 := ball_subset_ball' (by
    rw [dist_zero_right]; linarith)
  have hκC : κ * ((1 / 2) ^ σ * C₀) ≤ ε₄ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have h1 : (1 / 2 : ℝ) ^ σ ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (hσ₀.le.trans hσ)
    calc (1 / 2 : ℝ) ^ σ * C₀ ≤ 1 * C₀ := by gcongr
      _ ≤ 1 * (2 * (M + C₀)) := by linarith
      _ ≤ ε₄ * D * (2 * (M + C₀)) := by gcongr
      _ = _ := by ring
  have hbd (z : E) : |κ * u (x + (1 / 2 : ℝ) • z)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hκ, inv_mul_le_iff₀ (by positivity)]
    nlinarith [hM (x + (1 / 2 : ℝ) • z)]
  have hxy : ‖(2 : ℝ) • (y - x)‖ = 2 * dist x y := by
    rw [norm_smul, Real.norm_of_nonneg two_pos.le, dist_eq_norm, norm_sub_rev]
  have key := h0 σ hσ hσ2 _
    (hsub.const_mul_comp_affine (hσ₀.le.trans hσ) one_half_pos hκ hball hκC)
    (hsup.const_mul_comp_affine (hσ₀.le.trans hσ) one_half_pos hκ hball hκC) hbd
    ((2 : ℝ) • (y - x)) (by rw [mem_ball_zero_iff, hxy]; linarith)
  rw [hxy, Real.mul_rpow two_pos.le dist_nonneg, smul_smul, one_div_mul_cancel two_ne_zero,
    one_smul, add_sub_cancel, smul_zero, add_zero, ← mul_sub, abs_mul, abs_of_pos hκ,
    abs_sub_comm, inv_mul_le_iff₀ (by positivity)] at key
  calc |u x - u y| ≤ 2 * 2 ^ α * (C₁ * D) * dist x y ^ α * (M + C₀) := key.trans_eq (by ring)
    _ ≤ _ := by gcongr; exact le_max_left _ _

end EllipticRegularity

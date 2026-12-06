import PDEResearchLib.EllipticRegularity.Abstract.Nonlocal.Viscosity.Basic
import PDEResearchLib.EllipticRegularity.Abstract.Nonlocal.Viscosity.HarnackProof
import PDEResearchLib.EllipticRegularity.Abstract.Nonlocal.Viscosity.HolderProof
import PDEResearchLib.EllipticRegularity.Abstract.ABP
import PDEResearchLib.EllipticRegularity.Abstract.Harnack
import PDEResearchLib.EllipticRegularity.Abstract.Covering.Euclidean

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
  `measure_gt_le_rpow` of `Abstract/Harnack.lean`), scaled to balls;
* `Tail.lean`, `HarnackProof.lean`: the tail at a touching point and the core Harnack estimate
  (CS Thm 10.1); here: the local Harnack inequality and a Harnack chain;
* `HolderProof.lean`: measure-to-pointwise with tails and the oscillation iteration (CS Lemma 11.2);
  here: rescaling to `B_{1/2}(x)`.
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The Harnack inequality -/

variable (d) in
/-- **Local Harnack inequality**: if the inequalities hold in `B_ρ(z)` (`ρ ≤ 1`), then
`u ≤ H (u(z) + C₀)` on `B_{ρ R₀/2}(z)`. -/
theorem exists_apply_add_smul_le_mul_apply_add_of_isNonlocalPucci (hd : 0 < d) {lam Lam σ₀ : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ R₀ H : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 2 ∧ 0 ≤ H ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ (C₀ : ℝ) (u : E → ℝ) (z : E) (ρ : ℝ), 0 ≤ C₀ → 0 < ρ → ρ ≤ 1 →
      IsNonlocalPucciSub σ lam Lam (fun _ => -C₀) (ball z ρ) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ => C₀) (ball z ρ) u → (∀ x, 0 ≤ u x) →
      ∀ y ∈ ball (0 : E) (R₀ / 2), u (z + ρ • y) ≤ H * (u z + C₀) := by
  obtain ⟨R₀, T₀, γ, hR₀, hR₀1, hT₀, hγ, hcore⟩ := exists_mul_rpow_le_of_isNonlocalPucci d hd hl hlL
      hσ₀
  refine ⟨R₀, T₀ * (R₀ / 2) ^ (-γ), hR₀, hR₀1, by positivity, ?_⟩
  intro σ hσ hσ2 C₀ u z ρ hC₀ hρ hρ1 hsub hsup hu0 y hy
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hρσ : ρ ^ σ ≤ 1 := Real.rpow_le_one hρ.le hρ1 hσ0.le
  have hρσ0 : 0 ≤ ρ ^ σ := Real.rpow_nonneg hρ.le σ
  rw [← mul_one ρ] at hsub hsup
  have hsub' := hsub.comp_affine hσ0.le hρ
  have hsup' := hsup.comp_affine hσ0.le hρ
  -- for every `η ≥ u(z) + C₀`, `u(z + ρ y) ≤ η H`
  have key : ∀ η : ℝ, 0 < η → u z + C₀ ≤ η → u (z + ρ • y) ≤ η * (T₀ * (R₀ / 2) ^ (-γ)) := by
    intro η hη hηz
    set C' := η⁻¹ * (ρ ^ σ * C₀)
    have hC' : 0 ≤ C' := by positivity
    have hC'1 : C' ≤ 1 := by
      rw [inv_mul_le_one₀ hη]
      calc ρ ^ σ * C₀ ≤ 1 * C₀ := mul_le_mul_of_nonneg_right hρσ hC₀
        _ ≤ η := by linarith [hu0 z]
    have hv1 := (hsub'.const_mul (inv_pos.2 hη)).mono subset_rfl
      (g := fun _ => -C') fun x _ => by simp only [C']; ring_nf; rfl
    have hv2 := (hsup'.const_mul (inv_pos.2 hη)).mono subset_rfl
      (g := fun _ => C') fun x _ => le_rfl
    have hv0 : η⁻¹ * u (z + ρ • (0 : E)) ≤ 1 := by
      rw [smul_zero, add_zero, inv_mul_le_one₀ hη]; linarith
    have hyR : y ∈ closedBall (0 : E) R₀ := by
      rw [mem_ball_zero_iff] at hy; rw [mem_closedBall_zero_iff]; linarith
    have hc := hcore σ hσ hσ2 C' (fun y => η⁻¹ * u (z + ρ • y)) hC' hC'1 hv1 hv2
      (fun x => mul_nonneg (inv_nonneg.2 hη.le) (hu0 _)) hv0 y hyR
    have hRy : R₀ / 2 ≤ R₀ - ‖y‖ := by rw [mem_ball_zero_iff] at hy; linarith
    have h1 : (R₀ / 2) ^ γ ≤ (R₀ - ‖y‖) ^ γ := Real.rpow_le_rpow (by positivity) hRy hγ.le
    have h2 : η⁻¹ * u (z + ρ • y) * (R₀ / 2) ^ γ ≤ T₀ :=
      (mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.2 hη.le) (hu0 _))).trans hc
    have hR2 : 0 < (R₀ / 2) ^ γ := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hR2]
    calc u (z + ρ • y) * (R₀ / 2) ^ γ = η * (η⁻¹ * u (z + ρ • y) * (R₀ / 2) ^ γ) := by
          field_simp
      _ ≤ η * T₀ := mul_le_mul_of_nonneg_left h2 hη.le
      _ = _ := by ring
  set H := T₀ * (R₀ / 2) ^ (-γ)
  have hH : 0 ≤ H := by positivity
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hδ' : 0 < δ / (H + 1) := by positivity
  have := key (u z + C₀ + δ / (H + 1)) (by linarith [hu0 z]) (by linarith)
  have h1 : δ / (H + 1) * H < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  nlinarith

variable (d) in
/-- **Nonlocal Harnack inequality**, uniform as `σ → 2`. -/
theorem exists_apply_le_mul_apply_add_of_isNonlocalPucci (hd : 0 < d) {lam Lam σ₀ : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (C₀ : ℝ) (u : E → ℝ), 0 ≤ C₀ →
      IsNonlocalPucciSub σ lam Lam (fun _ => -C₀) (ball 0 1) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ => C₀) (ball 0 1) u → (∀ x, 0 ≤ u x) →
      ∀ x ∈ ball (0 : E) (1 / 2), u x ≤ C * (u 0 + C₀) := by
  obtain ⟨R₀, H, hR₀, hR₀1, hH, hloc⟩ := exists_apply_add_smul_le_mul_apply_add_of_isNonlocalPucci d
      hd hl hlL hσ₀
  set N : ℕ := ⌈2 / R₀⌉₊ + 1 with hN_def
  have hN : (2 / R₀ : ℝ) < N := by
    rw [hN_def]; push_cast; linarith [Nat.le_ceil (2 / R₀)]
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨(H + 1) ^ N, by positivity, ?_⟩
  intro σ hσ hσ2 C₀ u hC₀ hsub hsup hu0 x hx
  rw [mem_ball_zero_iff] at hx
  have step : ∀ j : ℕ, j < N → u ((((j + 1 : ℕ) : ℝ) / N) • x) + C₀ ≤
      (H + 1) * (u (((j : ℝ) / N) • x) + C₀) := by
    intro j hj
    set z : E := ((j : ℝ) / N) • x
    have hjN : (j : ℝ) / N ≤ 1 := by
      rw [div_le_one hN0]; exact_mod_cast hj.le
    have hz : ‖z‖ < 1 / 2 := by
      simp only [z, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ j / N)]
      calc (j : ℝ) / N * ‖x‖ ≤ 1 * ‖x‖ := by gcongr
        _ < 1 / 2 := by linarith
    have hball : ball z (1 / 2) ⊆ ball (0 : E) 1 := ball_subset_ball' (by
      rw [dist_zero_right]; linarith)
    set y : E := (2 / (N : ℝ)) • x
    have hy : y ∈ ball (0 : E) (R₀ / 2) := by
      rw [mem_ball_zero_iff]
      simp only [y, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / N)]
      have h1 : 2 / (N : ℝ) * ‖x‖ < 2 / N * (1 / 2) :=
        mul_lt_mul_of_pos_left hx (by positivity)
      have h2 : 2 / (N : ℝ) * (1 / 2) < R₀ / 2 := by
        rw [div_lt_iff₀ hR₀] at hN
        rw [show 2 / (N : ℝ) * (1 / 2) = 1 / N by ring, div_lt_iff₀ hN0]
        linarith
      linarith
    have hzy : z + (1 / 2 : ℝ) • y = (((j + 1 : ℕ) : ℝ) / N) • x := by
      simp only [z, y, smul_smul, ← add_smul]
      congr 1; push_cast; ring
    have h := hloc σ hσ hσ2 C₀ u z (1 / 2) hC₀ (by norm_num) (by norm_num)
      (hsub.mono hball fun _ _ => le_rfl) (hsup.mono hball fun _ _ => le_rfl) hu0 y hy
    rw [hzy] at h
    nlinarith [hu0 z]
  have hind : ∀ j : ℕ, j ≤ N → u (((j : ℝ) / N) • x) + C₀ ≤ (H + 1) ^ j * (u 0 + C₀) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := step j (by omega)
      have h2 := ih (by omega)
      calc u ((((j + 1 : ℕ) : ℝ) / N) • x) + C₀ ≤ (H + 1) * (u (((j : ℝ) / N) • x) + C₀) := h1
        _ ≤ (H + 1) * ((H + 1) ^ j * (u 0 + C₀)) := by gcongr
        _ = (H + 1) ^ (j + 1) * (u 0 + C₀) := by ring
  have := hind N le_rfl
  rw [div_self hN0.ne', one_smul] at this
  linarith

variable (d) in
/-- **Nonlocal interior Hölder estimate**, uniform as `σ → 2`. -/
theorem holder_isNonlocalPucci (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ (C₀ M : ℝ) (u : E → ℝ), 0 ≤ C₀ →
      IsNonlocalPucciSub σ lam Lam (fun _ => -C₀) (ball 0 1) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ => C₀) (ball 0 1) u → (∀ x, |u x| ≤ M) →
      ∀ x ∈ ball (0 : E) (1 / 2), ∀ y ∈ ball (0 : E) (1 / 2),
        |u x - u y| ≤ C * dist x y ^ α * (M + C₀) := by
  obtain ⟨α, C₁, ε₄, hα, hC₁, hε₄, h0⟩ := holder_at_zero d hd hl hlL hσ₀
  set B : ℝ := max (C₁ * max 1 (1 / ε₄)) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  refine ⟨α, 2 ^ (α + 1) * B, hα, by positivity, ?_⟩
  intro σ hσ hσ2 C₀ M u hC₀ hsub hsup hM x hx y hy
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hdist0 : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
  rw [mem_ball_zero_iff] at hx hy
  -- far apart: the trivial bound
  by_cases hfar : 1 / 2 ≤ dist x y
  · have h1 : 1 ≤ (2 * dist x y) ^ α := Real.one_le_rpow (by linarith) hα.le
    rw [Real.mul_rpow (by norm_num) dist_nonneg] at h1
    have h2 : |u x - u y| ≤ 2 * M := by
      have := abs_sub (u x) (u y); linarith [hM x, hM y]
    have h3 : (2 : ℝ) ^ (α + 1) = 2 * 2 ^ α := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    calc |u x - u y| ≤ 2 * M := h2
      _ ≤ 2 * (2 ^ α * dist x y ^ α) * M := by nlinarith
      _ ≤ 2 ^ (α + 1) * B * dist x y ^ α * (M + C₀) := by
          rw [h3]
          have : 0 ≤ 2 * 2 ^ α * dist x y ^ α := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hB1 this]
  rw [not_le] at hfar
  -- close: rescale `B_{1/2}(x)` to `B_1`
  set A : ℝ := M + C₀ / ε₄
  have hA0 : 0 ≤ A := by positivity
  rcases hA0.eq_or_lt with hA | hA
  · -- `M = C₀ = 0`: `u ≡ 0`
    have hMz : M = 0 := by
      have : C₀ / ε₄ ≥ 0 := by positivity
      linarith
    have hux : u x = 0 := abs_nonpos_iff.1 (hMz ▸ hM x)
    have huy : u y = 0 := abs_nonpos_iff.1 (hMz ▸ hM y)
    rw [hux, huy, sub_zero, abs_zero]; positivity
  set κ : ℝ := 1 / (2 * A)
  have hκ : 0 < κ := by positivity
  have hball : ball x (1 / 2 * 1) ⊆ ball (0 : E) 1 := ball_subset_ball' (by
    rw [dist_zero_right]; linarith)
  have hκC : κ * ((1 / 2) ^ σ * C₀) ≤ ε₄ := by
    have h1 : (1 / 2 : ℝ) ^ σ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hσ0.le
    have h2 : κ * C₀ ≤ ε₄ / 2 := by
      simp only [κ, A]
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : C₀ = ε₄ * (C₀ / ε₄) := by field_simp
      nlinarith
    calc κ * ((1 / 2) ^ σ * C₀) ≤ κ * (1 * C₀) := by gcongr
      _ ≤ ε₄ := by linarith
  have hsup' := ((hsup.mono hball fun _ _ => le_rfl).comp_affine hσ0.le
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul hκ |>.mono subset_rfl
      (g := fun _ => ε₄) fun _ _ => hκC
  have hsub' := ((hsub.mono hball fun _ _ => le_rfl).comp_affine hσ0.le
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul hκ |>.mono subset_rfl
      (g := fun _ => -ε₄) fun _ _ => by
        linarith [hκC, show κ * ((1 / 2) ^ σ * -C₀) = -(κ * ((1 / 2) ^ σ * C₀)) by ring]
  have hbd : ∀ z, |κ * u (x + (1 / 2 : ℝ) • z)| ≤ 1 / 2 := fun z => by
    rw [abs_mul, abs_of_pos hκ]
    calc κ * |u (x + (1 / 2 : ℝ) • z)| ≤ κ * A := by
          gcongr; exact (hM _).trans (le_add_of_nonneg_right (by positivity))
      _ = 1 / 2 := by simp only [κ]; field_simp
  set z : E := (2 : ℝ) • (y - x)
  have hz : z ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [dist_eq_norm, norm_sub_rev] at hfar; linarith
  have key := h0 σ hσ hσ2 _ hsub' hsup' hbd z hz
  have hxz : x + (1 / 2 : ℝ) • z = y := by
    simp only [z, smul_smul]; norm_num
  rw [hxz, smul_zero, add_zero, ← mul_sub, abs_mul, abs_of_pos hκ, abs_sub_comm] at key
  have hzn : ‖z‖ ^ α = 2 ^ α * dist x y ^ α := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), Real.mul_rpow (by norm_num) (norm_nonneg _),
      dist_eq_norm, norm_sub_rev]
  rw [hzn] at key
  -- `|u x − u y| ≤ 2A C₁ 2^α dist^α`
  have h1 : |u x - u y| ≤ 2 * A * (C₁ * (2 ^ α * dist x y ^ α)) := by
    have e : |u x - u y| = 2 * A * (κ * |u x - u y|) := by simp only [κ]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left key (by positivity)
  have hAB : 2 * A * C₁ ≤ 2 * B * (M + C₀) := by
    have h2 : C₁ * A ≤ C₁ * max 1 (1 / ε₄) * (M + C₀) := by
      have : A ≤ max 1 (1 / ε₄) * (M + C₀) := by
        simp only [A]
        have h3 : M ≤ max 1 (1 / ε₄) * M := le_mul_of_one_le_left hM0 (le_max_left _ _)
        have h4 : C₀ / ε₄ ≤ max 1 (1 / ε₄) * C₀ := by
          rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hC₀
        nlinarith
      calc C₁ * A ≤ C₁ * (max 1 (1 / ε₄) * (M + C₀)) := by gcongr
        _ = _ := by ring
    have h5 : C₁ * max 1 (1 / ε₄) ≤ B := le_max_left _ _
    have h6 : C₁ * max 1 (1 / ε₄) * (M + C₀) ≤ B * (M + C₀) := by gcongr
    nlinarith
  have h3 : (2 : ℝ) ^ (α + 1) = 2 * 2 ^ α := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  calc |u x - u y| ≤ 2 * A * (C₁ * (2 ^ α * dist x y ^ α)) := h1
    _ = (2 * A * C₁) * (2 ^ α * dist x y ^ α) := by ring
    _ ≤ (2 * B * (M + C₀)) * (2 ^ α * dist x y ^ α) := by gcongr
    _ = 2 ^ (α + 1) * B * dist x y ^ α * (M + C₀) := by rw [h3]; ring

end EllipticRegularity

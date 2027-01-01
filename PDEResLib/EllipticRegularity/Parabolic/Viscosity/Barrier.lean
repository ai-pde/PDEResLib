import PDEResLib.EllipticRegularity.Parabolic.Viscosity.Solutions

/-!
# The barrier of the parabolic Alexandrov–Bakelman–Pucci estimate

Let a supersolution `u` lie above an affine function `ℓ` of the space variable in a cylinder, touch
it at the vertex, and lie above `ℓ + h` in a half-space near the vertex, up to a time shortly before
the final time. Then `f` is at least of the size `h / r²` at some point of the cylinder: a Gaussian
centred in the half-space, which decays in time after the last time of the lower bound, would
otherwise be a strict subsolution below `u − ℓ`.

## Main results

* `exists_le_of_isParabolicPucciSuper_halfspace`.

## References

* K. Tso, *On an Aleksandrov–Bakelman type maximum principle for second-order parabolic equations*,
  Comm. Partial Differential Equations 10 (1985), 543–553.
-/

open Metric Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {lam Lam : ℝ}

/-- The function `h (e^{−a (s − t₁)/r²} (e^{−μ|y − z|²} − e₀) − (t₀ − s)/(K r²))`. -/
private def bump (h a t₁ r μ e₀ t₀ K : ℝ) (z : 𝔼 d) (p : ℝ × 𝔼 d) : ℝ :=
  h * (Real.exp (-a * (p.1 - t₁) / r ^ 2) * (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀) -
    (t₀ - p.1) / (K * r ^ 2))

/-- The bump is smooth. -/
private theorem contDiff_bump (h a t₁ r μ e₀ t₀ K : ℝ) (z : 𝔼 d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (bump h a t₁ r μ e₀ t₀ K z) := by
  have h1 : ContDiff ℝ n fun p : ℝ × 𝔼 d ↦ Real.exp (-μ * ‖p.2 - z‖ ^ 2) :=
    (contDiff_gauss z μ).comp contDiff_snd
  have h2 : ContDiff ℝ n fun p : ℝ × 𝔼 d ↦ Real.exp (-a * (p.1 - t₁) / r ^ 2) :=
    Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).div_const _)
  exact contDiff_const.mul ((h2.mul (h1.sub contDiff_const)).sub
    ((contDiff_const.sub contDiff_fst).div_const _))

/-- The time derivative of the bump plus an affine function of the space variable. -/
private theorem timeDeriv_bump (h a t₁ r μ e₀ t₀ K : ℝ) (z : 𝔼 d) (L : (𝔼 d) →L[ℝ] ℝ) (c : ℝ)
    (p : ℝ × 𝔼 d) :
    timeDeriv (fun q ↦ bump h a t₁ r μ e₀ t₀ K z q + (L q.2 + c)) p =
      h * (-a / r ^ 2 * Real.exp (-a * (p.1 - t₁) / r ^ 2) *
        (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀) + 1 / (K * r ^ 2)) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -a * (s - t₁) / r ^ 2) (-a * 1 / r ^ 2) p.1 :=
    (((hasDerivAt_id p.1).sub_const t₁).const_mul (-a)).div_const _
  have h2 : HasDerivAt (fun s : ℝ ↦ (t₀ - s) / (K * r ^ 2)) (-1 / (K * r ^ 2)) p.1 :=
    ((hasDerivAt_id p.1).const_sub t₀).div_const _
  have h3 := ((((h1.exp.mul_const (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀)).sub h2).const_mul h)
    |>.add_const (L p.2 + c))
  refine h3.deriv.trans ?_
  ring

/-- The spatial Hessian of the bump plus an affine function of the space variable. -/
private theorem spaceHessian_bump (h a t₁ r μ e₀ t₀ K : ℝ) (z : 𝔼 d) (L : (𝔼 d) →L[ℝ] ℝ) (c : ℝ)
    (p : ℝ × 𝔼 d) :
    spaceHessian (fun q ↦ bump h a t₁ r μ e₀ t₀ K z q + (L q.2 + c)) p =
      (h * Real.exp (-a * (p.1 - t₁) / r ^ 2)) •
        hessian (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2)) p.2 := by
  set k := h * Real.exp (-a * (p.1 - t₁) / r ^ 2) with hk
  have h1 : (fun x ↦ bump h a t₁ r μ e₀ t₀ K z (p.1, x) + (L x + c)) = fun x ↦
      (k * Real.exp (-μ * ‖x - z‖ ^ 2) + (-(k * e₀) - h * ((t₀ - p.1) / (K * r ^ 2)))) +
        (L x + c) := by
    funext x
    simp only [bump, hk]
    ring
  rw [spaceHessian, h1, hessian_add_affine (Eventually.of_forall fun y ↦
    (((hasFDerivAt_gauss z μ y).differentiableAt).const_mul k).add_const _), hessian_const_mul_add]

/-- The bump is a strict subsolution outside a small ball, and everywhere if it decays in time. -/
private theorem le_bump_operator {N B κ₀ a a' r ρ G e₀ : ℝ} (hN : 0 < N)
    (hB : B = 2 * N * (d * Lam)) (hNl : N * lam = d * Lam) (hB0 : 0 ≤ B) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hG : G = Real.exp (-(N / r ^ 2) * ρ ^ 2)) (he₀ : 0 < e₀) (heG : e₀ ≤ G) (hκ₀ : κ₀ = e₀ * B)
    (ha : (B + κ₀) / (Real.exp (-N) - e₀) = a) (hgap : e₀ < Real.exp (-N)) (ha0 : 0 ≤ a')
    (hcase : r ≤ ρ ∨ a' = a) :
    κ₀ / r ^ 2 ≤ a' / r ^ 2 * (G - e₀) +
      G * (4 * (N / r ^ 2) ^ 2 * lam * ρ ^ 2 - 2 * (N / r ^ 2) * d * Lam) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hG0 : 0 < G := he₀.trans_le heG
  have h1 : 4 * (N / r ^ 2) ^ 2 * lam * ρ ^ 2 - 2 * (N / r ^ 2) * d * Lam =
      (2 * B * (ρ ^ 2 / r ^ 2) - B) / r ^ 2 := by
    have h2 : 4 * (N / r ^ 2) ^ 2 * lam * ρ ^ 2 = 4 * N * (N * lam) * ρ ^ 2 / (r ^ 2 * r ^ 2) := by
      field_simp
    rw [h2, hNl, hB]
    field_simp
    ring
  rw [h1, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div]
  gcongr
  rcases le_or_gt r ρ with h | h
  · have h2 : 1 ≤ ρ ^ 2 / r ^ 2 := (one_le_div hr2).2 (by gcongr)
    have h3 : B ≤ 2 * B * (ρ ^ 2 / r ^ 2) - B := by nlinarith
    have h4 : 0 ≤ a' * (G - e₀) := mul_nonneg ha0 (by linarith)
    calc κ₀ = e₀ * B := hκ₀
      _ ≤ G * (2 * B * (ρ ^ 2 / r ^ 2) - B) := mul_le_mul heG h3 hB0 hG0.le
      _ ≤ _ := by linarith
  · obtain rfl : a' = a := hcase.resolve_left (not_le.2 h)
    have h2 : Real.exp (-N) ≤ G := by
      rw [hG, Real.exp_le_exp, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hr2]
      gcongr
    have h3 : G ≤ 1 := by
      rw [hG]
      exact Real.exp_le_one_iff.2 (by
        have : 0 ≤ N / r ^ 2 * ρ ^ 2 := by positivity
        linarith)
    have h4 : 0 ≤ 2 * B * (ρ ^ 2 / r ^ 2) := by positivity
    have h5 : B + κ₀ ≤ a' * (G - e₀) := by
      rw [← ha, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      gcongr
      rw [hκ₀]
      positivity
    have h6 : -B ≤ G * (2 * B * (ρ ^ 2 / r ^ 2) - B) := by nlinarith
    linarith

/-- **Barrier lemma.** There are `κ, K > 0` such that the following holds for supersolutions `u` in
`[t₀ − K r², t₀] × B_{7r}(x₀)`. If `u` lies above the affine function `ℓ = L + c` of the space
variable, touches it at `(t₀, x₀)`, and lies above `ℓ + h` (`h > 0`) on the half-space
`{⟪ν, y − x₀⟫ ≥ 2r}` (`|ν| = 1`) up to a time `t₁ ≥ t₀ − r²`, then `f ≥ κ h / r²` somewhere in the
cylinder. -/
theorem exists_le_of_isParabolicPucciSuper_halfspace (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ κ K : ℝ, 0 < κ ∧ 1 < K ∧ ∀ (u f : ℝ × (𝔼 d) → ℝ) (U : Set (ℝ × 𝔼 d)) (L : (𝔼 d) →L[ℝ] ℝ)
      (c t₀ t₁ r h : ℝ) (x₀ ν : 𝔼 d), IsParabolicPucciSuper lam Lam f U u → 0 < r → 0 < h →
      ‖ν‖ = 1 → t₀ - r ^ 2 ≤ t₁ → t₁ ≤ t₀ →
      Icc (t₀ - K * r ^ 2) t₀ ×ˢ ball x₀ (7 * r) ⊆ U →
      (∀ p ∈ Icc (t₀ - K * r ^ 2) t₀ ×ˢ ball x₀ (7 * r), L p.2 + c ≤ u p) →
      u (t₀, x₀) = L x₀ + c →
      (∀ s ∈ Icc (t₀ - K * r ^ 2) t₁, ∀ y ∈ ball x₀ (7 * r), 2 * r ≤ ⟪ν, y - x₀⟫ →
        L y + c + h ≤ u (s, y)) →
      ∃ p ∈ Icc (t₀ - K * r ^ 2) t₀ ×ˢ ball x₀ (7 * r), κ * h / r ^ 2 ≤ f p := by
  have hLam : 0 < Lam := hl.trans_le hlL
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set N : ℝ := d * Lam / lam with hN
  have hN0 : 0 < N := by positivity
  have hNl : N * lam = d * Lam := by rw [hN]; field_simp
  set B : ℝ := 2 * N * (d * Lam) with hB
  have hB0 : 0 < B := by positivity
  set e₀ : ℝ := Real.exp (-(49 / 4) * N) with he₀
  have he₀0 : 0 < e₀ := Real.exp_pos _
  have hgap : e₀ < Real.exp (-N) := Real.exp_lt_exp.2 (by linarith)
  set κ₀ : ℝ := e₀ * B with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  set a : ℝ := (B + κ₀) / (Real.exp (-N) - e₀) with ha
  have ha0 : 0 < a := div_pos (by positivity) (by linarith)
  set κ : ℝ := Real.exp (-a) * κ₀ / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set K : ℝ := 1 / κ + 1 with hK
  have hK1 : 1 < K := by rw [hK]; linarith [one_div_pos.2 hκ0]
  have hKκ : 1 / K ≤ κ := by
    rw [div_le_iff₀ (by linarith), hK, mul_add, mul_one_div_cancel hκ0.ne']
    linarith
  refine ⟨κ, K, hκ0, hK1, fun u f U L c t₀ t₁ r h x₀ ν hu hr hh hν ht₁ ht₁' hU hℓ hx₀ hH ↦ ?_⟩
  have hr2 : 0 < r ^ 2 := by positivity
  set μ : ℝ := N / r ^ 2 with hμ
  have hμ0 : 0 < μ := by positivity
  set R : ℝ := 7 / 2 * r with hR
  set z : 𝔼 d := x₀ + (3 * r) • ν with hz
  have he₀R : e₀ = Real.exp (-μ * R ^ 2) := by
    rw [he₀, hμ, hR]
    congr 1
    field_simp
    ring
  have hzx : ‖x₀ - z‖ = 3 * r := by
    rw [hz, sub_add_cancel_left, norm_neg, norm_smul, hν, Real.norm_of_nonneg (by positivity),
      mul_one]
  have hsplit : ∀ y, y - x₀ = (y - z) + (3 * r) • ν := fun y ↦ by rw [hz]; abel
  have hball : closedBall z R ⊆ ball x₀ (7 * r) := by
    refine closedBall_subset_ball' ?_
    rw [dist_comm, dist_eq_norm, hzx]
    linarith
  -- the barrier, which decays only after the time `t₁`
  set Ψ : ℝ × (𝔼 d) → ℝ := fun p ↦ h * (Real.exp (-a * max (p.1 - t₁) 0 / r ^ 2) *
    (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀) - (t₀ - p.1) / (K * r ^ 2)) with hΨ
  have hΨc : Continuous Ψ := by fun_prop
  set S : Set (ℝ × 𝔼 d) := Icc (t₀ - K * r ^ 2) t₀ ×ˢ closedBall z R with hS
  have hSC : S ⊆ Icc (t₀ - K * r ^ 2) t₀ ×ˢ ball x₀ (7 * r) := Set.prod_mono subset_rfl hball
  have hKr : 0 < K * r ^ 2 := by positivity
  have hrK : r ^ 2 < K * r ^ 2 := lt_mul_of_one_lt_left hr2 hK1
  have hFc : ContinuousOn (fun p ↦ u p - (L p.2 + c) - Ψ p) S :=
    ((hu.1.mono (hSC.trans hU)).sub (by fun_prop)).sub hΨc.continuousOn
  have hx₀S : ((t₀, x₀) : ℝ × 𝔼 d) ∈ S := by
    refine ⟨⟨by linarith, le_rfl⟩, ?_⟩
    rw [mem_closedBall, dist_eq_norm, hzx]
    linarith
  obtain ⟨p, hpS, hpmin⟩ := (isCompact_Icc.prod (isCompact_closedBall z R)).exists_isMinOn
    ⟨_, hx₀S⟩ hFc
  set m := u p - (L p.2 + c) - Ψ p with hm
  have hG1 : ∀ y : 𝔼 d, Real.exp (-μ * ‖y - z‖ ^ 2) ≤ 1 := fun y ↦
    Real.exp_le_one_iff.2 (by
      have := mul_nonneg hμ0.le (sq_nonneg ‖y - z‖)
      linarith)
  -- the minimum is negative
  have hm0 : m < 0 := by
    refine (hpmin hx₀S).trans_lt ?_
    have h1 : e₀ < Real.exp (-μ * ‖x₀ - z‖ ^ 2) := by
      rw [he₀R, hzx, Real.exp_lt_exp, neg_mul, neg_mul, neg_lt_neg_iff]
      gcongr
      rw [hR]
      linarith
    have h2 : 0 < Ψ (t₀, x₀) := by
      simp only [hΨ, sub_self, zero_div, sub_zero]
      exact mul_pos hh (mul_pos (Real.exp_pos _) (by linarith))
    simp only [hx₀, sub_self]
    linarith
  have hup := hℓ p (hSC hpS)
  have hΨp : 0 < Ψ p := by linarith
  have ht0 : 0 ≤ (t₀ - p.1) / (K * r ^ 2) := div_nonneg (by linarith [hpS.1.2]) hKr.le
  have hE0 := Real.exp_pos (-a * max (p.1 - t₁) 0 / r ^ 2)
  have hE1 : Real.exp (-a * max (p.1 - t₁) 0 / r ^ 2) ≤ 1 := by
    refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ hr2.le)
    have := mul_nonneg ha0.le (le_max_right (p.1 - t₁) 0)
    linarith
  -- it is not attained on the outer sphere
  have hpe : e₀ < Real.exp (-μ * ‖p.2 - z‖ ^ 2) := by
    have h1 := (pos_iff_pos_of_mul_pos hΨp).1 hh
    by_contra hcon
    push Not at hcon
    have := mul_nonneg hE0.le (sub_nonneg.2 hcon)
    linarith
  have hpR : ‖p.2 - z‖ < R := by
    rw [he₀R, Real.exp_lt_exp, neg_mul, neg_mul, neg_lt_neg_iff] at hpe
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_mul_lt_mul_left hpe hμ0.le)
  -- it is not attained at the initial time
  have hpt : t₀ - K * r ^ 2 < p.1 := by
    refine lt_of_le_of_ne hpS.1.1 fun hcon ↦ ?_
    have h1 : (t₀ - p.1) / (K * r ^ 2) = 1 := by
      rw [← hcon, sub_sub_cancel, div_self hKr.ne']
    have h2 := (pos_iff_pos_of_mul_pos hΨp).1 hh
    have h3 : Real.exp (-a * max (p.1 - t₁) 0 / r ^ 2) *
        (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀) ≤ 1 * 1 :=
      mul_le_mul hE1 (by linarith [hG1 p.2]) (by linarith) zero_le_one
    linarith
  -- before the time `t₁` it is attained outside a small ball
  have hpr : p.1 ≤ t₁ → r ≤ ‖p.2 - z‖ := fun hp ↦ by
    have htp : ⟪ν, p.2 - x₀⟫ < 2 * r := by
      by_contra hcon
      push Not at hcon
      have h1 := hH p.1 ⟨hpt.le, hp⟩ p.2 (hSC hpS).2 hcon
      have h2 : Ψ p ≤ h * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hh.le
        have h3 : Real.exp (-a * max (p.1 - t₁) 0 / r ^ 2) *
            (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀) ≤ 1 * 1 :=
          mul_le_mul hE1 (by linarith [hG1 p.2]) (by linarith) zero_le_one
        linarith
      have h3 : u (p.1, p.2) = u p := rfl
      linarith
    have hdec : ⟪ν, p.2 - x₀⟫ = ⟪ν, p.2 - z⟫ + 3 * r := by
      rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
      ring
    have hCS := abs_real_inner_le_norm ν (p.2 - z)
    rw [hν, one_mul] at hCS
    linarith [neg_abs_le ⟪ν, p.2 - z⟫]
  -- the smooth function which touches at the minimum
  obtain ⟨a', ha'0, ha'a, hcase, hloc⟩ : ∃ a' : ℝ, 0 ≤ a' ∧ a' ≤ a ∧ (r ≤ ‖p.2 - z‖ ∨ a' = a) ∧
      ((∀ᶠ q in 𝓝 p, q.1 ≤ p.1 → Ψ q = bump h a' t₁ r μ e₀ t₀ K z q) ∧
        (0 < a' → t₁ < p.1)) := by
    rcases le_or_gt p.1 t₁ with hp | hp
    · refine ⟨0, le_rfl, ha0.le, Or.inl (hpr hp), .of_forall fun q hq ↦ ?_,
        fun h ↦ (lt_irrefl _ h).elim⟩
      simp only [hΨ, bump, max_eq_right (by linarith : q.1 - t₁ ≤ 0)]
      simp
    · refine ⟨a, ha0.le, le_rfl, Or.inr rfl, ?_, fun _ ↦ hp⟩
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq _
      simp only [hΨ, bump, max_eq_left (by linarith : 0 ≤ q.1 - t₁)]
  have hΨp' : Ψ p = bump h a' t₁ r μ e₀ t₀ K z p := hloc.1.self_of_nhds le_rfl
  have key := hu.2 p (hU (hSC hpS)) (fun q ↦ bump h a' t₁ r μ e₀ t₀ K z q + (L q.2 + (c + m)))
    ((contDiff_bump _ _ _ _ _ _ _ _ _).add ((L.contDiff.comp contDiff_snd).add
      contDiff_const)).contDiffAt (by rw [← hΨp', hm]; ring) (by
    have h1 : ∀ᶠ q : ℝ × 𝔼 d in 𝓝 p, t₀ - K * r ^ 2 < q.1 ∧ q.2 ∈ ball z R :=
      (continuous_fst.continuousAt.eventually (lt_mem_nhds hpt)).and
        (continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds
          (by rwa [mem_ball, dist_eq_norm] : p.2 ∈ ball z R)))
    filter_upwards [h1, hloc.1] with q hq hq2 hqp
    have h2 : m ≤ u q - (L q.2 + c) - Ψ q :=
      hpmin ⟨⟨hq.1.le, hqp.trans hpS.1.2⟩, ball_subset_closedBall hq.2⟩
    rw [← hq2 hqp]
    linarith)
  refine ⟨p, hSC hpS, ?_⟩
  dsimp only at key
  rw [timeDeriv_bump, spaceHessian_bump, pucciMinus_smul (by positivity)] at key
  set T := Real.exp (-a' * (p.1 - t₁) / r ^ 2) with hT
  have hTa : Real.exp (-a) ≤ T := by
    rw [hT, Real.exp_le_exp, le_div_iff₀ hr2]
    rcases ha'0.eq_or_lt with h0 | h0
    · rw [← h0]
      nlinarith
    · have h1 := hloc.2 h0
      have h2 : p.1 - t₁ ≤ r ^ 2 := by linarith [hpS.1.2]
      have h3 : a' * (p.1 - t₁) ≤ a * r ^ 2 := mul_le_mul ha'a h2 (by linarith) ha0.le
      linarith
  have hT0 : 0 < T := Real.exp_pos _
  have h1 := le_pucciMinus_hessian_gauss hl hlL z p.2 hμ0.le
  have h2 := le_bump_operator (d := d) (Lam := Lam) (lam := lam) (ρ := ‖p.2 - z‖) hN0 hB hNl hB0.le
    hr (norm_nonneg _) rfl he₀0 (by rw [← hμ]; exact hpe.le) hκ₀ rfl hgap ha'0 hcase
  rw [← hμ] at h2
  have h3 : κ₀ / r ^ 2 ≤ a' / r ^ 2 * (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀) +
      pucciMinus lam Lam (hessian (fun y ↦ Real.exp (-μ * ‖y - z‖ ^ 2)) p.2) := by linarith
  have h4 : 2 * κ / r ^ 2 ≤ T * (κ₀ / r ^ 2) := by
    rw [hκ, ← mul_div_assoc T]
    refine div_le_div_of_nonneg_right ?_ hr2.le
    linarith [mul_le_mul_of_nonneg_right hTa hκ₀0.le]
  have h5 : 1 / (K * r ^ 2) ≤ κ / r ^ 2 := by
    rw [← div_div]
    gcongr
  have h6 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h3 hT0.le)) hh.le
  have h7 := mul_le_mul_of_nonneg_left h5 hh.le
  have h8 : κ * h / r ^ 2 = h * (2 * κ / r ^ 2) - h * (κ / r ^ 2) := by ring
  rw [h8]
  have h9 : h * (-a' / r ^ 2 * T * (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀) + 1 / (K * r ^ 2)) =
      -(h * (T * (a' / r ^ 2 * (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀)))) + h * (1 / (K * r ^ 2)) := by
    ring
  rw [h9] at key
  linarith

end EllipticRegularity.Parabolic

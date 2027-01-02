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

/-- **Comparison with a continuous function.** Let `u` be a supersolution on `U`, `K ⊆ U` compact
and `V` a set of points which have a neighbourhood in the past inside `K`. If `Ψ ≤ u` on `K ∖ V` and
`u < Ψ` at some point of `K`, then at some point `p ∈ V` with `u(p) < Ψ(p)`, the minimum of `u − Ψ`
over `K`, one has `𝓜⁻(D²φ) − ∂ₜφ ≤ f` for every `C²` function `φ` which touches `Ψ` at `p` from
below and from the past. -/
theorem IsParabolicPucciSuper.exists_forall_pucciMinus_sub_timeDeriv_le
    {u f Ψ : ℝ × (𝔼 d) → ℝ} {U K V : Set (ℝ × 𝔼 d)} (hu : IsParabolicPucciSuper lam Lam f U u)
    (hK : IsCompact K) (hKU : K ⊆ U) (hV : ∀ p ∈ V, ∀ᶠ q in 𝓝 p, q.1 ≤ p.1 → q ∈ K)
    (hΨ : ContinuousOn Ψ K) {z₀ : ℝ × 𝔼 d} (hz₀ : z₀ ∈ K) (h₀ : u z₀ < Ψ z₀)
    (hle : ∀ q ∈ K, q ∉ V → Ψ q ≤ u q) :
    ∃ p ∈ V, p ∈ K ∧ u p < Ψ p ∧ ∀ φ : ℝ × (𝔼 d) → ℝ, ContDiffAt ℝ 2 φ p → φ p = Ψ p →
      (∀ᶠ q in 𝓝 p, q.1 ≤ p.1 → φ q ≤ Ψ q) →
      pucciMinus lam Lam (spaceHessian φ p) - timeDeriv φ p ≤ f p := by
  obtain ⟨p, hpK, hmin⟩ := hK.exists_isMinOn ⟨z₀, hz₀⟩ ((hu.1.mono hKU).sub hΨ)
  have h1 : u p - Ψ p ≤ u z₀ - Ψ z₀ := hmin hz₀
  have hpV : p ∈ V := by
    by_contra h
    linarith [hle p hpK h]
  refine ⟨p, hpV, hpK, by linarith, fun φ hφ he hφΨ ↦ ?_⟩
  have h2 := hu.2 p (hKU hpK) (fun q ↦ 1 * φ q + (u p - Ψ p))
    ((contDiffAt_const.mul hφ).add contDiffAt_const) (by rw [he]; ring) (by
      filter_upwards [hV p hpV, hφΨ] with q hq hq' hqp
      have : u p - Ψ p ≤ u q - Ψ q := hmin (hq hqp)
      linarith [hq' hqp])
  dsimp only at h2
  rw [spaceHessian_const_mul_add, timeDeriv_const_mul_add, one_smul, one_mul] at h2
  linarith

/-- The bump is a strict subsolution outside a small ball, and everywhere if it decays in time. -/
private theorem le_bump_operator {N B a a' r ρ e₀ : ℝ} (hB : B = 2 * N * (d * Lam))
    (hNl : N * lam = d * Lam) (hN : 0 < N) (hB0 : 0 ≤ B) (hr : 0 < r)
    (heG : e₀ ≤ Real.exp (-(N / r ^ 2) * ρ ^ 2)) (ha : B + e₀ * B ≤ a * (Real.exp (-N) - e₀))
    (ha0 : 0 ≤ a') (hcase : r ≤ ρ ∨ a' = a) :
    e₀ * B / r ^ 2 ≤ a' / r ^ 2 * (Real.exp (-(N / r ^ 2) * ρ ^ 2) - e₀) +
      Real.exp (-(N / r ^ 2) * ρ ^ 2) *
        (4 * (N / r ^ 2) ^ 2 * lam * ρ ^ 2 - 2 * (N / r ^ 2) * d * Lam) := by
  have hr2 : 0 < r ^ 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = ρ ^ 2 / r ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h1 : 4 * (N / r ^ 2) ^ 2 * lam * ρ ^ 2 - 2 * (N / r ^ 2) * d * Lam =
      (2 * B * s - B) / r ^ 2 := by
    rw [hB, ← hNl, hs, mul_assoc _ (d : ℝ), ← hNl]
    field_simp
    ring
  have h2 : -(N / r ^ 2) * ρ ^ 2 = -(N * s) := by rw [hs]; ring
  rw [h2] at heG ⊢
  rw [h1, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div]
  gcongr
  set G := Real.exp (-(N * s))
  have hG0 : 0 < G := Real.exp_pos _
  rcases le_or_gt 1 s with h | h
  · have h3 : B ≤ 2 * B * s - B := by nlinarith
    linarith [mul_le_mul heG h3 hB0 hG0.le, mul_nonneg ha0 (sub_nonneg.2 heG)]
  · obtain rfl : a' = a := hcase.resolve_left fun h' ↦
      h.not_ge (by rw [hs, one_le_div hr2]; gcongr)
    have h3 : Real.exp (-N) ≤ G := Real.exp_le_exp.2 (by nlinarith)
    have h4 : G ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h5 : a' * (Real.exp (-N) - e₀) ≤ a' * (G - e₀) := by gcongr
    linarith [mul_le_mul_of_nonneg_right h4 hB0, mul_nonneg hG0.le (mul_nonneg hB0 hs0)]

/-- **The constants of the barrier.** For `N, B > 0` and `e₀ = e^{−49N/4}` there are `a, κ > 0` and
`K > 1` with `B + e₀ B ≤ a (e^{−N} − e₀)`, `2κ ≤ e^{−a} e₀ B` and `1 ≤ κ K`. -/
private theorem exists_barrier_constants {N B : ℝ} (hN : 0 < N) (hB : 0 < B) :
    ∃ a κ K : ℝ, 0 < a ∧ 0 < κ ∧ 1 < K ∧
      B + Real.exp (-(49 / 4) * N) * B ≤ a * (Real.exp (-N) - Real.exp (-(49 / 4) * N)) ∧
      2 * κ ≤ Real.exp (-a) * (Real.exp (-(49 / 4) * N) * B) ∧ 1 ≤ κ * K := by
  have hgap : 0 < Real.exp (-N) - Real.exp (-(49 / 4) * N) :=
    sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  set a := (B + Real.exp (-(49 / 4) * N) * B) / (Real.exp (-N) - Real.exp (-(49 / 4) * N))
  set κ := Real.exp (-a) * (Real.exp (-(49 / 4) * N) * B) / 2
  have hκ : 0 < κ := by positivity
  refine ⟨a, κ, 1 / κ + 1, by positivity, hκ, by linarith [one_div_pos.2 hκ],
    (div_mul_cancel₀ _ hgap.ne').ge, (mul_div_cancel₀ _ two_ne_zero).le, ?_⟩
  rw [mul_add, mul_one_div_cancel hκ.ne']
  linarith

/-- The bump with the factor `e^{−a (s − t₁)⁺/r²}`, which decays in time only after the time `t₁`.
-/
private def lateBump (h a t₁ r μ e₀ t₀ K : ℝ) (z : 𝔼 d) (p : ℝ × 𝔼 d) : ℝ :=
  h * (Real.exp (-a * max (p.1 - t₁) 0 / r ^ 2) * (Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀) -
    (t₀ - p.1) / (K * r ^ 2))

/-- Up to the time `t₀` the late bump is at most `h`, and it is nonpositive at the time `t₀ − K r²`
and where `e^{−μ|y − z|²} = e₀`. -/
private theorem lateBump_le {h a t₁ r μ e₀ t₀ K : ℝ} {z : 𝔼 d} {p : ℝ × 𝔼 d} (hh : 0 ≤ h)
    (ha : 0 ≤ a) (hμ : 0 ≤ μ) (he₀ : 0 ≤ e₀) (hr : 0 < K * r ^ 2) (hp : p.1 ≤ t₀) :
    lateBump h a t₁ r μ e₀ t₀ K z p ≤ h ∧
      (p.1 = t₀ - K * r ^ 2 ∨ Real.exp (-μ * ‖p.2 - z‖ ^ 2) = e₀ →
        lateBump h a t₁ r μ e₀ t₀ K z p ≤ 0) := by
  have h1 : Real.exp (-a * max (p.1 - t₁) 0 / r ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha) (le_max_right _ _)) (sq_nonneg r))
  have h2 : Real.exp (-μ * ‖p.2 - z‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hμ) (sq_nonneg _))
  have h3 := (mul_le_of_le_one_right (Real.exp_pos (-a * max (p.1 - t₁) 0 / r ^ 2)).le
    (by linarith : Real.exp (-μ * ‖p.2 - z‖ ^ 2) - e₀ ≤ 1)).trans h1
  have h4 : 0 ≤ (t₀ - p.1) / (K * r ^ 2) := div_nonneg (by linarith) hr.le
  refine ⟨mul_le_of_le_one_right hh (by linarith), fun h5 ↦
    mul_nonpos_of_nonneg_of_nonpos hh ?_⟩
  rcases h5 with h5 | h5
  · rw [h5, sub_sub_cancel, div_self hr.ne']
    rw [h5] at h3
    linarith
  · rw [h5, sub_self, mul_zero]
    linarith

/-- Near a point `p` and up to its time, the late bump agrees with a bump: without decay if
`p.1 ≤ t₁`, and with the same decay after the time `t₁`. -/
private theorem exists_eventually_bump_eq {h a t₁ r μ e₀ t₀ K : ℝ} {z : 𝔼 d} {p : ℝ × 𝔼 d}
    (ha : 0 ≤ a) (hr : 0 < r) (ht₁ : t₀ - r ^ 2 ≤ t₁) (hp : p.1 ≤ t₀) :
    ∃ a' : ℝ, 0 ≤ a' ∧ (p.1 ≤ t₁ ∨ a' = a) ∧ -a ≤ -a' * (p.1 - t₁) / r ^ 2 ∧
      ∀ᶠ q in 𝓝 p, q.1 ≤ p.1 →
        bump h a' t₁ r μ e₀ t₀ K z q = lateBump h a t₁ r μ e₀ t₀ K z q := by
  rcases le_or_gt p.1 t₁ with h1 | h1
  · refine ⟨0, le_rfl, Or.inl h1, by simpa using ha, .of_forall fun q hq ↦ ?_⟩
    simp [bump, lateBump, max_eq_right (by linarith : q.1 - t₁ ≤ 0)]
  · refine ⟨a, ha, Or.inr rfl, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity), neg_mul, neg_mul, neg_le_neg_iff]
      gcongr
      linarith
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h1)] with q hq _
      simp only [bump, lateBump, max_eq_left (by linarith : 0 ≤ q.1 - t₁)]

/-- **The operator on the bump.** With the constants of the barrier, the bump plus an affine
function satisfies `𝓜⁻(D²φ) − ∂ₜφ ≥ κ h / r²` at a point `p` where the Gaussian is at least `e₀`, if
`p` lies outside the small ball or the bump decays in time. -/
private theorem le_operator_bump (hl : 0 < lam) (hlL : lam ≤ Lam) {N B a a' κ K r h e₀ t₀ t₁ : ℝ}
    (hB : B = 2 * N * (d * Lam)) (hNl : N * lam = d * Lam) (hN : 0 < N) (hB0 : 0 < B)
    (he₀ : 0 < e₀) (ha : B + e₀ * B ≤ a * (Real.exp (-N) - e₀))
    (hκa : 2 * κ ≤ Real.exp (-a) * (e₀ * B)) (hK : 0 < K) (hκK : 1 ≤ κ * K) (hr : 0 < r)
    (hh : 0 < h) (ha' : 0 ≤ a') {z : 𝔼 d} {p : ℝ × 𝔼 d}
    (hp : e₀ ≤ Real.exp (-(N / r ^ 2) * ‖p.2 - z‖ ^ 2)) (hcase : r ≤ ‖p.2 - z‖ ∨ a' = a)
    (hTa : -a ≤ -a' * (p.1 - t₁) / r ^ 2) (L : (𝔼 d) →L[ℝ] ℝ) (c : ℝ) :
    κ * h / r ^ 2 ≤
      pucciMinus lam Lam (spaceHessian
        (fun q ↦ bump h a' t₁ r (N / r ^ 2) e₀ t₀ K z q + (L q.2 + c)) p) -
      timeDeriv (fun q ↦ bump h a' t₁ r (N / r ^ 2) e₀ t₀ K z q + (L q.2 + c)) p := by
  rw [timeDeriv_bump, spaceHessian_bump, pucciMinus_smul (by positivity)]
  have h1 := (le_bump_operator hB hNl hN hB0.le hr hp ha ha' hcase).trans
    (add_le_add_right (le_pucciMinus_hessian_gauss hl hlL z p.2 (by positivity)) _)
  have h2 := mul_le_mul (Real.exp_le_exp.2 hTa) h1 (by positivity) (Real.exp_pos _).le
  have h3 : 2 * κ / r ^ 2 ≤ Real.exp (-a) * (e₀ * B / r ^ 2) := by
    rw [← mul_div_assoc]
    gcongr
  have h4 : 1 / (K * r ^ 2) ≤ κ / r ^ 2 := by
    rw [← div_div]
    gcongr
    rwa [div_le_iff₀ hK]
  have h7 : κ * h / r ^ 2 = h * (2 * κ / r ^ 2) - h * (κ / r ^ 2) := by ring
  rw [h7]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (h3.trans h2) hh.le)
    (mul_le_mul_of_nonneg_left h4 hh.le)).trans (le_of_eq ?_)
  ring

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
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = d * Lam / lam := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have hNl : N * lam = d * Lam := by rw [hN]; field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * N * (d * Lam) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨a, κ, K, ha0, hκ0, hK1, ha, hκa, hκK⟩ := exists_barrier_constants hN0 hB0
  set e₀ : ℝ := Real.exp (-(49 / 4) * N) with he₀
  have he₀0 : 0 < e₀ := Real.exp_pos _
  refine ⟨κ, K, hκ0, hK1, fun u f U L c t₀ t₁ r h x₀ ν hu hr hh hν ht₁ ht₁' hU hℓ hx₀ hH ↦ ?_⟩
  have hr2 : 0 < r ^ 2 := by positivity
  have hμ : 0 ≤ N / r ^ 2 := by positivity
  set z : 𝔼 d := x₀ + (3 * r) • ν with hz
  have he₀R : e₀ = Real.exp (-(N / r ^ 2) * (7 / 2 * r) ^ 2) := by
    rw [he₀]
    congr 1
    field_simp
    ring
  have hzx : ‖x₀ - z‖ = 3 * r := by
    rw [hz, sub_add_cancel_left, norm_neg, norm_smul, hν, Real.norm_of_nonneg (by positivity),
      mul_one]
  have hKr : 0 < K * r ^ 2 := by positivity
  have hSC := Set.prod_mono (subset_refl (Icc (t₀ - K * r ^ 2) t₀))
    (closedBall_add_smul_subset_ball (x₀ := x₀) hν hr)
  have hgauss : ∀ y : 𝔼 d, ‖y - z‖ < 7 / 2 * r →
      e₀ < Real.exp (-(N / r ^ 2) * ‖y - z‖ ^ 2) := fun y hy ↦ by
    rw [he₀R, Real.exp_lt_exp, neg_mul, neg_mul, neg_lt_neg_iff]
    gcongr
  -- compare `u` with `ℓ` plus the late bump
  obtain ⟨p, ⟨hpt, hpR, hpH⟩, hpS, -, key⟩ := hu.exists_forall_pucciMinus_sub_timeDeriv_le
    (isCompact_Icc.prod (isCompact_closedBall z (7 / 2 * r))) (hSC.trans hU)
    (V := {p | p.1 ∈ Ioc (t₀ - K * r ^ 2) t₀ ∧ p.2 ∈ ball z (7 / 2 * r) ∧
      (p.1 ≤ t₁ → ⟪ν, p.2 - x₀⟫ < 2 * r)})
    (fun p hp ↦ by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp.1.1),
        continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp.2.1)] with q hq hq' hqp
      exact ⟨⟨hq.le, hqp.trans hp.1.2⟩, ball_subset_closedBall hq'⟩)
    (Ψ := fun p ↦ lateBump h a t₁ r (N / r ^ 2) e₀ t₀ K z p + (L p.2 + c))
    (by unfold lateBump; fun_prop) (z₀ := (t₀, x₀))
    ⟨⟨by linarith, le_rfl⟩, by rw [mem_closedBall, dist_eq_norm, hzx]; linarith⟩ (by
      have : 0 < lateBump h a t₁ r (N / r ^ 2) e₀ t₀ K z (t₀, x₀) := by
        simp only [lateBump, sub_self, zero_div, sub_zero]
        exact mul_pos hh (mul_pos (Real.exp_pos _)
          (sub_pos.2 (hgauss x₀ (by rw [hzx]; linarith))))
      linarith) fun p hp hpV ↦ by
      obtain ⟨h1, h2⟩ := lateBump_le (t₁ := t₁) (r := r) (z := z) hh.le ha0.le hμ he₀0.le hKr hp.1.2
      by_cases h3 : p.1 = t₀ - K * r ^ 2 ∨ ‖p.2 - z‖ = 7 / 2 * r
      · linarith [h2 (h3.imp_right fun h ↦ by rw [h, ← he₀R]), hℓ p (hSC hp)]
      · push Not at h3
        obtain ⟨h5, h6⟩ : p.1 ≤ t₁ ∧ 2 * r ≤ ⟪ν, p.2 - x₀⟫ := by
          by_contra! h5
          exact hpV ⟨⟨hp.1.1.lt_of_ne' h3.1, hp.1.2⟩,
            mem_ball_iff_norm.2 ((mem_closedBall_iff_norm.1 hp.2).lt_of_ne h3.2), h5⟩
        linarith [hH p.1 ⟨hp.1.1, h5⟩ p.2 (hSC hp).2 h6]
  rw [mem_ball_iff_norm] at hpR
  -- the smooth function which touches at the minimum
  obtain ⟨a', ha'0, hcase, hTa, hloc⟩ := exists_eventually_bump_eq (h := h) (μ := N / r ^ 2)
    (e₀ := e₀) (K := K) (z := z) ha0.le hr ht₁ hpt.2
  have hkey := key (fun q ↦ bump h a' t₁ r (N / r ^ 2) e₀ t₀ K z q + (L q.2 + c))
    ((contDiff_bump h a' t₁ r (N / r ^ 2) e₀ t₀ K z).add
      ((L.contDiff.comp contDiff_snd).add contDiff_const)).contDiffAt
    (congrArg (· + (L p.2 + c)) (hloc.self_of_nhds le_rfl))
    (hloc.mono fun q hq hqp ↦ (congrArg (· + (L q.2 + c)) (hq hqp)).le)
  exact ⟨p, hSC hpS, (le_operator_bump hl hlL hB hNl hN0 hB0 he₀0 ha hκa (by linarith) hκK hr hh
    ha'0 (hgauss _ hpR).le (hcase.imp_left fun hp ↦ by
      linarith [sub_lt_norm_sub_add_smul hν (hpH hp) (t := 3 * r)]) hTa L c).trans hkey⟩

end EllipticRegularity.Parabolic

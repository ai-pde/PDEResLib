import PDEResLib.EllipticRegularity.Elliptic.Viscosity.WeakHarnack

/-!
# The local maximum principle for subsolutions

* `localMax_isPucciSub_core` — normalized form: for `u ∈ S̲(λ, Λ, f)` in `B_1` with
  `⨍_{B_1} (u⁺)^p ≤ 1` and `‖f‖_{L^d(B_1)} ≤ δ`, `u ≤ T` in `B_{1/2}` (`T, δ` depend on
  `d, λ, Λ, p`);
* `localMax_isPucciSub_unit` — the local maximum principle (Caffarelli–Cabré, Thm 4.8(1)):
  `u(x) ≤ C ((⨍_{B_1} (u⁺)^p)^{1/p} + ‖f‖_{L^d(B_1)})` for `x ∈ B_{1/2}`, any `p > 0`;
* `localMax_isPucciSub_ball` — the same in a ball `B_R(z)`, with `R ‖f‖_{L^d(B_R(z))}`.

**Proof of the core** (Caffarelli–Cabré's argument, with the weak Harnack inequality as input). Let
`γ = d/p` and let `t₀ = max_{B̄_{3/4}} u⁺ (3/4 − |x|)^γ`, attained at `x₀`; it suffices to bound
`t₀`.
If `t₀` is large, then `ν = u(x₀)` is large, `R = (3/4 − |x₀|)/2`, and `u ≤ κν` on `B_{θR}(x₀)` with
`κ = (1 − θ/2)^{−γ}` close to `1`. Weak Harnack for `κν − u ≥ 0` shows that `{u ≤ ν/2}` fills at
most half of `A = B_{θR/4}(x₀)`, so `{u > ν/2}` fills half of `A`; Chebyshev and `⨍ (u⁺)^p ≤ 1` then
give `(ν/2)^p |A| ≤ 2 |B_1|`, i.e. `t₀^p ≤ 2^{1+p} (8/θ)^d`.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 4.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `X^{1/ε} ≤ Y` gives `X ≤ Y^ε`. -/
theorem le_ofReal_rpow_of_rpow_one_div_le {X : ENNReal} {ε Y : ℝ} (hε : 0 < ε) (hY : 0 ≤ Y)
    (h : X ^ (1 / ε) ≤ ENNReal.ofReal Y) : X ≤ ENNReal.ofReal (Y ^ ε) := by
  have := ENNReal.rpow_le_rpow h hε.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hε.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hY hε.le] at this

/-- **Chebyshev** on a measurable set `A` for a function continuous on `A`:
`c^q |{y ∈ A : c ≤ g y}| ≤ ∫_A g^q` (`c, q ≥ 0`, `g ≥ 0` where used). -/
theorem ofReal_rpow_mul_volume_le {A S : Set E} (hA : MeasurableSet A) {g : E → ℝ}
    (hg : ContinuousOn g A) {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hS : S ⊆ A)
    (hSg : ∀ y ∈ S, c ≤ g y) :
    ENNReal.ofReal (c ^ q) * volume S ≤ ∫⁻ y in A, ENNReal.ofReal (g y ^ q) := by
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀
    (((hg.aemeasurable hA).pow_const q).ennreal_ofReal) (ENNReal.ofReal (c ^ q)))
  rw [Measure.restrict_apply' hA]
  gcongr
  intro y hy
  exact ⟨ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc (hSg y hy) hq), hS hy⟩

/-- The algebra closing the local maximum principle: if `t = ν (2R)^γ` with `γ p = d` and
`(ν/2)^p (θR/4)^d ≤ 2`, then `t^p ≤ 2^{1+p} (8/θ)^d`. -/
theorem rpow_le_of_mul_rpow_le {t ν R θ p γ : ℝ} (hν : 0 ≤ ν) (hR : 0 < R) (hθ : 0 < θ)
    (hγp : γ * p = d) (ht : t = ν * (2 * R) ^ γ)
    (h : (ν / 2) ^ p * (θ * R / 4) ^ d ≤ 2) : t ^ p ≤ 2 ^ (1 + p) * (8 / θ) ^ d := by
  have halg : (ν / 2) ^ p * (θ * R / 4) ^ d = t ^ p * (θ / 8) ^ d / 2 ^ p := by
    rw [show θ * R / 4 = θ / 8 * (2 * R) by ring, mul_pow, ht, Real.mul_rpow hν (by positivity),
      ← Real.rpow_mul (by positivity), hγp,
      Real.rpow_natCast, Real.div_rpow hν (by norm_num)]
    ring
  have h8 : (θ / 8) ^ d * (8 / θ) ^ d = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm θ 8, div_self (by positivity), one_pow]
  have h1 : t ^ p * (θ / 8) ^ d ≤ 2 * 2 ^ p := by
    rw [halg, div_le_iff₀ (by positivity)] at h
    exact h
  calc t ^ p = t ^ p * (θ / 8) ^ d * (8 / θ) ^ d := by rw [mul_assoc, h8, mul_one]
    _ ≤ 2 * 2 ^ p * (8 / θ) ^ d := by gcongr
    _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_one]

/-- The function `u` is at most `κ * ν` on the ball of radius `θ * R` (step in the proof of
`localMax_isPucciSub_core`). -/
private theorem localMax_isPucciSub_core_hupper {d : ℕ} (p : ℝ) {γ : ℝ} (hγ_def : γ = d / p)
    (hγ0 : 0 < γ) {θ : ℝ} (hθ1 : θ ≤ 1) (u : E → ℝ) {ρ₀ : ℝ} (hρ₀_def : ρ₀ = 3 / 4) {g : E → ℝ}
    (hg_def : g = fun y ↦ max (u y) 0 * (ρ₀ - ‖y‖) ^ γ) {x₀ : E}
    (hmax : IsMaxOn g (closedBall 0 ρ₀) x₀) (hx₀ρ : ‖x₀‖ < ρ₀) {ν : ℝ} (hν_def : ν = u x₀) {R : ℝ}
    (hR : R = (ρ₀ - ‖x₀‖) / 2) (hR0 : 0 < R) (hR1 : 2 * R ≤ 1) (ht₀ : g x₀ = ν * (2 * R) ^ γ)
    (hθR : θ * R ≤ R) (hB'K : ball x₀ (θ * R) ⊆ closedBall 0 ρ₀) {κ : ℝ}
    (hκ : κ = (1 - θ / 2) ^ (-γ)) (hκ1 : 1 ≤ κ) (hq : 0 < (1 - θ / 2) ^ γ) :
    ∀ y ∈ ball x₀ (θ * R), u y ≤ κ * ν := by
  subst hκ hR hν_def hg_def hρ₀_def hγ_def
  set γ : ℝ := d / p with hγ_def
  set ρ₀ : ℝ := 3 / 4 with hρ₀_def
  set g : E → ℝ := fun y ↦ max (u y) 0 * (ρ₀ - ‖y‖) ^ γ with hg_def
  set ν : ℝ := u x₀ with hν_def
  set R : ℝ := (ρ₀ - ‖x₀‖) / 2 with hR
  set κ : ℝ := (1 - θ / 2) ^ (-γ) with hκ
  intro y hy
  have hdist : 2 * R * (1 - θ / 2) ≤ ρ₀ - ‖y‖ := by
    rw [mem_ball, dist_eq_norm] at hy
    have : 2 * R * (1 - θ / 2) = ρ₀ - ‖x₀‖ - θ * R := by rw [hR]; ring
    linarith [norm_le_norm_sub_add y x₀]
  have hpow : (2 * R) ^ γ * (1 - θ / 2) ^ γ ≤ (ρ₀ - ‖y‖) ^ γ := by
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow (by nlinarith) hdist hγ0.le
  have h2 : max (u y) 0 * (1 - θ / 2) ^ γ * (2 * R) ^ γ ≤ ν * (2 * R) ^ γ :=
    calc max (u y) 0 * (1 - θ / 2) ^ γ * (2 * R) ^ γ
        = max (u y) 0 * ((2 * R) ^ γ * (1 - θ / 2) ^ γ) := by ring
      _ ≤ max (u y) 0 * (ρ₀ - ‖y‖) ^ γ := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
      _ ≤ g x₀ := hmax (hB'K hy)
      _ = _ := ht₀
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  calc u y ≤ max (u y) 0 := le_max_left _ _
    _ = max (u y) 0 * (1 - θ / 2) ^ γ * κ := by
      rw [hκ, Real.rpow_neg (by linarith), mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]
    _ ≤ ν * κ := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = κ * ν := mul_comm _ _

/-- The right-hand side has small `L^d` norm on the ball of radius `θ * R` (step in the proof of
`localMax_isPucciSub_core`). -/
private theorem localMax_isPucciSub_core_hfB {d : ℕ} {η₀ θ : ℝ} {f : E → ℝ}
    (hf : eLpNorm f (↑d : ENNReal) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal η₀)
    {x₀ : E} {R : ℝ} (hR0 : 0 < R) (hR1 : 2 * R ≤ 1) (hθR : θ * R ≤ R)
    (hB'1 : ball x₀ (θ * R) ⊆ ball 0 1) : ENNReal.ofReal (θ * R) * eLpNorm (fun y ↦ 1 * -f y) d
    (volume.restrict (ball x₀ (θ * R))) ≤ ENNReal.ofReal η₀ := by
  have h1 : eLpNorm (fun y ↦ 1 * -f y) d (volume.restrict (ball x₀ (θ * R))) ≤
      eLpNorm f d (volume.restrict (ball 0 1)) := by
    simp only [one_mul]
    rw [show (fun y ↦ -f y) = -f from rfl, eLpNorm_neg]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hB'1)
  calc _ ≤ 1 * eLpNorm f d (volume.restrict (ball 0 1)) := by
        gcongr
        rw [ENNReal.ofReal_le_one]
        linarith
    _ ≤ _ := by rw [one_mul]; exact hf

/-- The quantity `W` is at most half of `(ν / 2) ^ ε` (step in the proof of
`localMax_isPucciSub_core`). -/
private theorem localMax_isPucciSub_core_hWle (d : ℕ) (p : ℝ) {ε Cw : ℝ} (hε : 0 < ε) (hCw : 0 < Cw)
    {γ : ℝ} (hγ_def : γ = d / p) {η₀ : ℝ} (hη₀ : η₀ = (1 / 2) ^ (1 / ε) / (4 * Cw)) (hη₀0 : 0 < η₀)
    (θ : ℝ) (u : E → ℝ) (x₀ : E) {ν : ℝ} (hν_def : ν = u x₀) (hν0 : 0 < u x₀) (hν1 : 1 ≤ ν) {κ : ℝ}
    (hκ_def : κ = (1 - θ / 2) ^ (-γ)) (hθκ : κ < 1 + η₀) (hκ1 : 1 ≤ κ) {W : ℝ}
    (hW_def : W = (Cw * ((κ - 1) * ν + η₀)) ^ ε) : W ≤ (ν / 2) ^ ε / 2 := by
  subst hW_def hκ_def hν_def hη₀ hγ_def
  set γ : ℝ := d / p with hγ_def
  set η₀ : ℝ := (1 / 2) ^ (1 / ε) / (4 * Cw) with hη₀
  set ν : ℝ := u x₀ with hν_def
  set κ : ℝ := (1 - θ / 2) ^ (-γ) with hκ_def
  set W : ℝ := (Cw * ((κ - 1) * ν + η₀)) ^ ε with hW_def
  have h1 : Cw * ((κ - 1) * ν + η₀) ≤ (1 / 2) ^ (1 / ε) * (ν / 2) := by
    have h2 : (κ - 1) * ν ≤ η₀ * ν := mul_le_mul_of_nonneg_right (by linarith) hν0.le
    have h3 : η₀ ≤ η₀ * ν := le_mul_of_one_le_right hη₀0.le hν1
    have h4 : Cw * (2 * η₀ * ν) = (1 / 2) ^ (1 / ε) * (ν / 2) := by
      rw [hη₀]; field_simp; ring
    calc Cw * ((κ - 1) * ν + η₀) ≤ Cw * (2 * η₀ * ν) :=
          mul_le_mul_of_nonneg_left (by linarith) hCw.le
      _ = _ := h4
  calc W ≤ ((1 / 2) ^ (1 / ε) * (ν / 2)) ^ ε :=
        Real.rpow_le_rpow (by positivity) h1 hε.le
    _ = (ν / 2) ^ ε / 2 := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        one_div_mul_cancel hε.ne', Real.rpow_one]
      ring

/-- **Local maximum principle**, normalized form. -/
theorem localMax_isPucciSub_core (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {p : ℝ}
    (hp : 0 < p) :
    ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧ ∀ u f : E → ℝ, IsPucciSub lam Lam f (ball 0 1) u →
      ContinuousOn f (ball 0 1) →
      ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (max (u y) 0 ^ p) ≤ volume (ball (0 : E) 1) →
      eLpNorm f d (volume.restrict (ball (0 : E) 1)) ≤ ENNReal.ofReal δ →
      ∀ x ∈ ball (0 : E) (1 / 2), u x ≤ T := by
  obtain ⟨ε, Cw, hε, hCw, hwh⟩ := exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_ball hd hl hlL
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set γ : ℝ := d / p with hγ
  have hγ0 : 0 < γ := by positivity
  have hγp : γ * p = d := by rw [hγ]; field_simp
  set η₀ : ℝ := (1 / 2) ^ (1 / ε) / (4 * Cw) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  -- `θ ∈ (0, 1]` with `(1 − θ/2)^{−γ} < 1 + η₀`
  obtain ⟨θ, hθκ, hθ0, hθ1⟩ : ∃ θ : ℝ, (1 - θ / 2) ^ (-γ) < 1 + η₀ ∧ 0 < θ ∧ θ ≤ 1 := by
    have hcont : ContinuousAt (fun θ : ℝ ↦ (1 - θ / 2) ^ (-γ)) 0 :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), (1 - θ / 2) ^ (-γ) < 1 + η₀ :=
      hcont.eventually (gt_mem_nhds (by
          simp only [zero_div, sub_zero, Real.one_rpow, lt_add_iff_pos_right]
          positivity))
    obtain ⟨θ, h, hθ⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨θ, h, hθ.1, hθ.2⟩
  set Λ₀ : ℝ := 2 ^ (1 + p) * (8 / θ) ^ d with hΛ₀
  set T₀ : ℝ := max 1 (Λ₀ ^ (1 / p)) with hT₀
  have hT₀1 : 1 ≤ T₀ := le_max_left _ _
  refine ⟨T₀ * 4 ^ γ, η₀, by positivity, hη₀0, fun u f hu hfc hI hf x hx ↦ ?_⟩
  set ρ₀ : ℝ := 3 / 4 with hρ₀
  have hK1 : closedBall (0 : E) ρ₀ ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  set g : E → ℝ := fun y ↦ max (u y) 0 * (ρ₀ - ‖y‖) ^ γ with hg
  have hmaxc : ContinuousOn (fun y ↦ max (u y) 0) (closedBall 0 ρ₀) := by
    have := hu.1.mono hK1; fun_prop
  have hgc : ContinuousOn g (closedBall 0 ρ₀) :=
    hmaxc.mul
      ((continuousOn_const.sub continuous_norm.continuousOn).rpow_const fun _ _ ↦ Or.inr hγ0.le)
  obtain ⟨x₀, hx₀K, hmax⟩ := (isCompact_closedBall (0 : E) ρ₀).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hgc
  -- the key bound `g(x₀) ≤ T₀`
  have hbound : g x₀ ≤ T₀ := by
    by_contra hcon
    push Not at hcon
    -- `ν = u(x₀) > 0`, `|x₀| < ρ₀`, `R = (ρ₀ − |x₀|)/2`, `g(x₀) = ν (2R)^γ`, `ν ≥ 1`
    have hν0 : 0 < u x₀ := by
      by_contra h
      push Not at h
      have : g x₀ = 0 := by simp [hg, max_eq_right h]
      linarith
    have hx₀ρ : ‖x₀‖ < ρ₀ := by
      rcases (mem_closedBall_zero_iff.1 hx₀K).lt_or_eq with h | h
      · exact h
      · exfalso
        have : g x₀ = 0 := by simp [hg, h, Real.zero_rpow hγ0.ne']
        linarith
    set ν := u x₀ with hν
    set R : ℝ := (ρ₀ - ‖x₀‖) / 2 with hR
    have hR0 : 0 < R := half_pos (sub_pos.2 hx₀ρ)
    have hR1 : 2 * R ≤ 1 := by rw [hR]; linarith [norm_nonneg x₀]
    have ht₀ : g x₀ = ν * (2 * R) ^ γ := by
      rw [show g x₀ = max (u x₀) 0 * (ρ₀ - ‖x₀‖) ^ γ from rfl, max_eq_left hν0.le,
        show ρ₀ - ‖x₀‖ = 2 * R by rw [hR]; ring]
    have hν1 : 1 ≤ ν := by
      have : (2 * R) ^ γ ≤ 1 := Real.rpow_le_one (by positivity) hR1 hγ0.le
      nlinarith
    -- on `B' = B_{θR}(x₀)`, `u ≤ κν` with `κ = (1 − θ/2)^{−γ}`
    have hθR : θ * R ≤ R := mul_le_of_le_one_left hR0.le hθ1
    have hB'K : ball x₀ (θ * R) ⊆ closedBall 0 ρ₀ := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_closedBall_zero_iff]
      have h2R : 2 * R = ρ₀ - ‖x₀‖ := by rw [hR]; ring
      linarith [norm_le_norm_sub_add y x₀]
    have hB'1 : ball x₀ (θ * R) ⊆ ball 0 1 := hB'K.trans hK1
    set κ : ℝ := (1 - θ / 2) ^ (-γ) with hκ
    have hκ1 : 1 ≤ κ :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
    have hq : 0 < (1 - θ / 2) ^ γ := Real.rpow_pos_of_pos (by linarith) _
    have hupper : ∀ y ∈ ball x₀ (θ * R), u y ≤ κ * ν := localMax_isPucciSub_core_hupper p rfl hγ0
        hθ1 u rfl rfl hmax hx₀ρ rfl hR hR0 hR1 ht₀ hθR hB'K hκ hκ1 hq
    -- `w = κν − u ≥ 0` is a supersolution in `B'`; weak Harnack on `B'`
    have hw : IsPucciSuper lam Lam (fun y ↦ 1 * -f y) (ball x₀ (θ * R))
        (fun y ↦ 1 * -u y + κ * ν) := by
      have h1 : IsPucciSuper lam Lam (fun y ↦ -f y) (ball x₀ (θ * R)) (fun y ↦ -u y) :=
        isPucciSuper_neg_iff.2 (by simpa using hu.mono hB'1)
      exact h1.affine hl hlL zero_le_one _
    set w : E → ℝ := fun y ↦ 1 * -u y + κ * ν with hw_def
    have hwh' := hwh w (fun y ↦ 1 * -f y) x₀ (θ * R) (by positivity) hw
      (continuousOn_const.mul (hfc.mono hB'1).neg)
      (fun y hy ↦ by simp only [hw_def]; linarith [hupper y hy]) x₀ (mem_ball_self (by positivity))
    have hfB : ENNReal.ofReal (θ * R) * eLpNorm (fun y ↦ 1 * -f y) d (volume.restrict (ball x₀ (θ *
        R))) ≤ ENNReal.ofReal η₀ := localMax_isPucciSub_core_hfB hf hR0 hR1 hθR hB'1
    have hκν : 0 ≤ (κ - 1) * ν := mul_nonneg (by linarith) hν0.le
    set W : ℝ := (Cw * ((κ - 1) * ν + η₀)) ^ ε with hW
    have havg : ⨍⁻ y in ball x₀ (θ * R / 4), ENNReal.ofReal (w y ^ ε) ∂volume ≤
        ENNReal.ofReal W := by
      refine le_ofReal_rpow_of_rpow_one_div_le hε (by positivity) (hwh'.trans ?_)
      have hwx₀ : w x₀ = (κ - 1) * ν := by simp only [hw_def, ← hν]; ring
      rw [hwx₀, ENNReal.ofReal_mul hCw.le, ENNReal.ofReal_add hκν hη₀0.le]
      gcongr
    have hWle : W ≤ (ν / 2) ^ ε / 2 := localMax_isPucciSub_core_hWle d p hε hCw rfl hη₀ hη₀0 θ u x₀
        rfl hν0 hν1 rfl hθκ hκ1 rfl
    -- the measure estimates on `A = B_{θR/4}(x₀)`
    set A := ball x₀ (θ * R / 4) with hA
    have hA1 : A ⊆ ball x₀ (θ * R) := ball_subset_ball (by nlinarith)
    have hvolA0 : volume A ≠ 0 := (measure_ball_pos _ _ (by positivity)).ne'
    have hvolAtop : volume A ≠ ⊤ := measure_ball_lt_top.ne
    set E₁ := {y | y ∈ A ∧ u y ≤ ν / 2} with hE₁def
    set E₂ := {y | y ∈ A ∧ ν / 2 < u y} with hE₂def
    have hE₁A : E₁ ⊆ A := fun y hy ↦ hy.1
    have hE₂A : E₂ ⊆ A := fun y hy ↦ hy.1
    have hwc : ContinuousOn w A :=
      (continuousOn_const.mul (hu.1.mono (hA1.trans hB'1)).neg).add continuousOn_const
    have hE₁ : ENNReal.ofReal ((ν / 2) ^ ε) * volume E₁ ≤ ENNReal.ofReal W * volume A :=
      calc _ ≤ ∫⁻ y in A, ENNReal.ofReal (w y ^ ε) :=
            ofReal_rpow_mul_volume_le measurableSet_ball hwc (by positivity) hε.le
              hE₁A fun y hy ↦ by
                simp only [hw_def]; nlinarith [hy.2]
        _ = (⨍⁻ y in A, ENNReal.ofReal (w y ^ ε) ∂volume) * volume A := by
            rw [setLAverage_eq, ENNReal.div_mul_cancel hvolA0 hvolAtop]
        _ ≤ _ := by gcongr
    have hmax1 : ContinuousOn (fun y ↦ max (u y) 0) (ball (0 : E) 1) := by
      have := hu.1; fun_prop
    have hE₂ : ENNReal.ofReal ((ν / 2) ^ p) * volume E₂ ≤ volume (ball (0 : E) 1) :=
      (ofReal_rpow_mul_volume_le measurableSet_ball hmax1 (by positivity) hp.le
        (hE₂A.trans (hA1.trans hB'1)) fun y hy ↦ hy.2.le.trans (le_max_left _ _)).trans hI
    have hAE : volume A ≤ volume E₁ + volume E₂ :=
      (measure_mono fun y hy ↦ (le_or_gt (u y) (ν / 2)).elim (fun h ↦ Or.inl ⟨hy, h⟩)
        fun h ↦ Or.inr ⟨hy, h⟩).trans (measure_union_le _ _)
    have hE₁' : volume E₁ ≤ ENNReal.ofReal (1 / 2) * volume A := by
      have hc : ENNReal.ofReal ((ν / 2) ^ ε) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      refine (ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).1 (hE₁.trans ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      linarith
    -- pass to real numbers
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hvolA : volume A = ENNReal.ofReal ((θ * R / 4) ^ d) * volume (ball (0 : E) 1) := by
      rw [hA, Measure.addHaar_ball volume x₀ (by positivity), finrank_euclideanSpace_fin]
    set β := (volume (ball (0 : E) 1)).toReal with hβdef
    have hβ : 0 < β := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    have hB1 : volume (ball (0 : E) 1) = ENNReal.ofReal β :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have hE₁top : volume E₁ ≠ ⊤ := ((measure_mono hE₁A).trans_lt hvolAtop.lt_top).ne
    have hE₂top : volume E₂ ≠ ⊤ := ((measure_mono hE₂A).trans_lt hvolAtop.lt_top).ne
    set a : ℝ := (θ * R / 4) ^ d with ha
    have hAr : (volume A).toReal = a * β := by
      rw [hvolA, hB1, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have r1 : a * β ≤ (volume E₁).toReal + (volume E₂).toReal := by
      rw [← hAr, ← ENNReal.toReal_add hE₁top hE₂top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hE₁top, hE₂top⟩) hAE
    have r2 : (volume E₁).toReal ≤ 1 / 2 * (a * β) := by
      rw [← hAr, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolAtop) hE₁'
    have r3 : (ν / 2) ^ p * (volume E₂).toReal ≤ β := by
      rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (ν / 2) ^ p), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne hE₂
    have hfinal : (ν / 2) ^ p * a ≤ 2 := by
      have h1 : a * β ≤ 2 * (volume E₂).toReal := by linarith
      have h2 : (ν / 2) ^ p * a * β ≤ 2 * β :=
        calc (ν / 2) ^ p * a * β = (ν / 2) ^ p * (a * β) := by ring
          _ ≤ (ν / 2) ^ p * (2 * (volume E₂).toReal) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * ((ν / 2) ^ p * (volume E₂).toReal) := by ring
          _ ≤ 2 * β := by linarith
      exact le_of_mul_le_mul_right h2 hβ
    -- contradiction with `g(x₀) > T₀`
    have hlt : Λ₀ < (g x₀) ^ p := by
      have h1 : Λ₀ ^ (1 / p) < g x₀ := (le_max_right _ _).trans_lt hcon
      have h2 := Real.rpow_lt_rpow (by positivity) h1 hp
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h2
    have hle := rpow_le_of_mul_rpow_le hν0.le hR0 hθ0 hγp ht₀ hfinal
    linarith
  -- conclusion
  have hxK : x ∈ closedBall (0 : E) ρ₀ :=
    ball_subset_closedBall (ball_subset_ball (by norm_num) hx)
  have hgx : g x ≤ T₀ := (hmax hxK).trans hbound
  have hx4 : (1 / 4 : ℝ) ^ γ ≤ (ρ₀ - ‖x‖) ^ γ := by
    refine Real.rpow_le_rpow (by norm_num) ?_ hγ0.le
    rw [mem_ball_zero_iff] at hx
    linarith
  have h4 : (1 / 4 : ℝ) ^ γ * 4 ^ γ = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have : max (u x) 0 * (1 / 4 : ℝ) ^ γ ≤ T₀ :=
    (mul_le_mul_of_nonneg_left hx4 (le_max_right _ _)).trans hgx
  calc u x ≤ max (u x) 0 * ((1 / 4 : ℝ) ^ γ * 4 ^ γ) := by rw [h4, mul_one]; exact le_max_left _ _
    _ ≤ T₀ * 4 ^ γ := by rw [← mul_assoc]; gcongr

/-- **Local maximum principle** in `B_1`, for any exponent `p > 0`. -/
theorem localMax_isPucciSub_unit (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : E → ℝ, IsPucciSub lam Lam f (ball 0 1) u →
      ContinuousOn f (ball 0 1) → ∀ x ∈ ball (0 : E) (1 / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          ((⨍⁻ y in ball (0 : E) 1, ENNReal.ofReal (max (u y) 0 ^ p) ∂volume) ^ (1 / p) +
            eLpNorm f d (volume.restrict (ball (0 : E) 1))) := by
  obtain ⟨T, δ, hT, hδ, hcore⟩ := localMax_isPucciSub_core hd hl hlL hp
  refine ⟨T * (1 + 1 / δ), by positivity, fun u f hu hfc x hx ↦ ?_⟩
  set Avg := ⨍⁻ y in ball (0 : E) 1, ENNReal.ofReal (max (u y) 0 ^ p) ∂volume
  set F := eLpNorm f d (volume.restrict (ball (0 : E) 1))
  have hC : ENNReal.ofReal (T * (1 + 1 / δ)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rcases eq_top_or_lt_top (Avg ^ (1 / p)) with hA | hA
  · rw [hA, top_add, ENNReal.mul_top hC]; exact le_top
  rcases eq_top_or_lt_top F with hF | hF
  · rw [hF, add_top, ENNReal.mul_top hC]; exact le_top
  have hvol0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hvoltop : volume (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  -- the bound `u(x) ≤ T τ` for `τ ≥ (⨍ (u⁺)^p)^{1/p}`, `τ ≥ ‖f‖/δ`
  have hτ : ∀ τ : ℝ, 0 < τ → Avg ^ (1 / p) ≤ ENNReal.ofReal τ → F ≤ ENNReal.ofReal (δ * τ) →
      u x ≤ T * τ := by
    intro τ hτ0 hAτ hFτ
    have hv := hu.affine hl hlL (inv_nonneg.2 hτ0.le) 0
    have hAvg := le_ofReal_rpow_of_rpow_one_div_le hp hτ0.le hAτ
    have hint : ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (max (τ⁻¹ * u y + 0) 0 ^ p) ≤
        volume (ball (0 : E) 1) := by
      calc ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (max (τ⁻¹ * u y + 0) 0 ^ p)
          = ∫⁻ y in ball (0 : E) 1,
              ENNReal.ofReal (τ ^ (-p)) * ENNReal.ofReal (max (u y) 0 ^ p) := by
            refine lintegral_congr fun y ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity), add_zero, Real.rpow_neg hτ0.le,
              ← Real.inv_rpow hτ0.le, ← Real.mul_rpow (by positivity) (le_max_right _ _),
              mul_max_of_nonneg _ _ (inv_nonneg.2 hτ0.le), mul_zero]
        _ = ENNReal.ofReal (τ ^ (-p)) * (Avg * volume (ball (0 : E) 1)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              show Avg = ⨍⁻ y in ball (0 : E) 1, ENNReal.ofReal (max (u y) 0 ^ p) ∂volume from rfl,
              setLAverage_eq, ENNReal.div_mul_cancel hvol0 hvoltop]
        _ ≤ ENNReal.ofReal (τ ^ (-p)) * (ENNReal.ofReal (τ ^ p) * volume (ball (0 : E) 1)) := by
            gcongr
        _ = volume (ball (0 : E) 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hτ0,
              neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have key := hcore _ _ hv (continuousOn_const.mul hfc) hint
      (by
        rw [show (fun y ↦ τ⁻¹ * f y) = τ⁻¹ • f from rfl, eLpNorm_const_smul,
          Real.eNorm_of_nonneg (by positivity)]
        calc ENNReal.ofReal τ⁻¹ * F ≤ ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (δ * τ) := by gcongr
          _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp) x hx
    rw [add_zero, inv_mul_le_iff₀ hτ0] at key
    linarith
  -- let `η → 0`
  set a := (Avg ^ (1 / p)).toReal
  have ha : Avg ^ (1 / p) = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA.ne).symm
  have hFr : F = ENNReal.ofReal F.toReal := (ENNReal.ofReal_toReal hF.ne).symm
  have hmain := le_ofReal_mul_of_forall_pos hT (by positivity : 0 ≤ a + F.toReal / δ)
    fun η hη ↦ ENNReal.ofReal_le_ofReal (hτ _ (by positivity)
      (by
        rw [ha]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [div_nonneg (ENNReal.toReal_nonneg (a := F)) hδ.le])
      (by
        refine (le_of_eq hFr).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : δ * (F.toReal / δ) = F.toReal := by field_simp
        rw [mul_add, mul_add, h1]
        nlinarith [mul_nonneg hδ.le (ENNReal.toReal_nonneg (a := Avg ^ (1 / p))), mul_pos hδ hη]))
  refine hmain.trans ?_
  conv_rhs => rw [ha, hFr, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hT.le
  have : F.toReal / δ ≤ 1 / δ * (a + F.toReal) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [ENNReal.toReal_nonneg (a := Avg ^ (1 / p))])
      (by positivity)
  rw [add_mul, one_mul]
  linarith [ENNReal.toReal_nonneg (a := F)]

/-- **Local maximum principle** in a ball `B_R(z)`. -/
theorem localMax_isPucciSub_ball (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : E → ℝ) (z : E) (R : ℝ), 0 < R → IsPucciSub lam Lam f (ball z R) u →
      ContinuousOn f (ball z R) → ∀ x ∈ ball z (R / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          ((⨍⁻ y in ball z R, ENNReal.ofReal (max (u y) 0 ^ p) ∂volume) ^ (1 / p) +
            ENNReal.ofReal R * eLpNorm f d (volume.restrict (ball z R))) := by
  obtain ⟨C, hC, hlm⟩ := localMax_isPucciSub_unit hd hl hlL hp
  refine ⟨C, hC, fun u f z R hR hu hfc x hx ↦ ?_⟩
  have hpre : ∀ ρ, (fun y ↦ z + R • y) ⁻¹' ball z (R * ρ) = ball 0 ρ := fun ρ ↦ by
    simpa only [smul_zero, add_zero] using preimage_affine_ball z 0 hR ρ
  have h1 : (fun y ↦ z + R • y) ⁻¹' ball z R = ball 0 1 := by simpa using hpre 1
  have hv := hu.comp_affine z hR
  rw [h1] at hv
  have hxz : z + R • (R⁻¹ • (x - z)) = x := by simp [smul_smul, hR.ne']
  have key := hlm _ _ hv
    (continuousOn_const.mul (hfc.comp (by fun_prop : Continuous fun y ↦ z + R • y).continuousOn
      fun y hy ↦ by rw [← h1] at hy; exact hy)) (R⁻¹ • (x - z)) (by
      rw [← hpre, Set.mem_preimage, hxz, mul_one_div]; exact hx)
  rw [hxz, ← h1,
    setLAverage_comp_affine volume z hR (ball z R) fun y ↦ ENNReal.ofReal (max (u y) 0 ^ p),
    show (fun y ↦ R ^ 2 * f (z + R • y)) = R ^ 2 • fun y ↦ f (z + R • y) from rfl,
    eLpNorm_const_smul, eLpNorm_comp_affine hd z hR _
      (hfc.aestronglyMeasurable measurableSet_ball), Real.eNorm_of_nonneg (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at key
  convert key using 4
  field_simp

end EllipticRegularity

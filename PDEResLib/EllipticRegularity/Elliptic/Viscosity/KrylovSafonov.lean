import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Harnack
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration

/-!
# Krylov–Safonov theory for the Pucci classes

For viscosity solutions in the Pucci classes `S̲(λ, Λ, f)` (`𝓜⁺(D²u) ≥ f`) and `S̄(λ, Λ, f)`
(`𝓜⁻(D²u) ≤ f`) in `B_1 ⊆ ℝᵈ`, with `f` continuous (Caffarelli–Cabré, Ch. 4):

* `exists_setLAverage_rpow_le_mul_add_of_isPucciSuper` — **weak Harnack / `L^ε` estimate** (Thm
  4.8(2)): for `u ≥ 0` in `S̄`,
  `(⨍_{B_{1/4}} u^ε)^{1/ε} ≤ C (u(x) + ‖f‖_{L^d(B_1)})` for every `x ∈ B_{1/4}`;
* `localMax_isPucciSub` — **local maximum principle** (Thm 4.8(1)): for `u ∈ S̲` and any `p > 0`,
  `u(x) ≤ C_p ((⨍_{B_1} (u⁺)^p)^{1/p} + ‖f‖_{L^d(B_1)})` for `x ∈ B_{1/2}`;
* `exists_apply_le_mul_apply_add_of_isPucci` — **Harnack inequality** (Thm 4.3): for `u ≥ 0` in
  `S̲ ∩ S̄`,
  `u(x) ≤ C (u(y) + ‖f‖_{L^d(B_1)})` for `x, y ∈ B_{1/2}`;
* `holder_isPucci` — **interior Hölder estimate** (Prop 4.10): for `u ∈ S̲ ∩ S̄` with `|u| ≤ M` in
  `B_1`, `|u(x) − u(y)| ≤ C |x − y|^α (M + ‖f‖_{L^d(B_1)})` for `x, y ∈ B_{1/2}`.

`C, α, ε` depend only on `d, λ, Λ` (and `p`). The proof: the basic measure estimate (barrier + ABP,
Lemma 4.5) gives the dyadic point estimate, and the abstract engine
(`Foundations/Mechanisms/Harnack.lean`: covering, `L^ε` lemma, layer cake) does the rest. Statements
are in `ℝ≥0∞` so that infinite integrals or norms make them trivially true rather than false.

The steps are in the helper files: `Elliptic/Viscosity/Scaling.lean` (affine changes of
variables), `Elliptic/Viscosity/MeasureEstimate.lean` (barrier and Lemma 4.5),
`Elliptic/Viscosity/PointEstimate.lean` (dyadic point estimate and the `L^ε` estimate),
`Elliptic/Viscosity/WeakHarnack.lean`, `Elliptic/Viscosity/LocalMax.lean` and
`Elliptic/Viscosity/Harnack.lean`. The Hölder estimate is proved here: Harnack for
`b − u` and `u − a` with `a ≤ u ≤ b` on `B_r(x)` gives the oscillation decay
`osc_{B_{r/2}} ≤ η osc_{B_r} + K r` (`η < 1`, `exists_oscillation_le_of_isPucci`), and
`exists_abs_sub_le_rpow_of_oscillation_decay` (`Foundations/Mechanisms/Iteration.lean`) iterates it.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 4.
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

/-- **Weak Harnack inequality** for nonnegative supersolutions. -/
theorem exists_setLAverage_rpow_le_mul_add_of_isPucciSuper (d : ℕ) (hd : 0 < d) {lam Lam : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ u f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPucciSuper lam Lam f (ball 0 1) u → ContinuousOn f (ball 0 1) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ u x) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4),
        (⨍⁻ y in ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4), ENNReal.ofReal (u y ^ ε) ∂volume) ^
        (1 / ε) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (u x) +
            eLpNorm f d (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
  exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_unit hd hl hlL

/-- **Local maximum principle** for subsolutions. -/
theorem localMax_isPucciSub (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPucciSub lam Lam f (ball 0 1) u → ContinuousOn f (ball 0 1) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          ((⨍⁻ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          ENNReal.ofReal (max (u y) 0 ^ p) ∂volume) ^ (1 / p) +
            eLpNorm f d (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
  localMax_isPucciSub_unit hd hl hlL hp

/-- **Harnack inequality** for nonnegative solutions of the Pucci inequalities. -/
theorem exists_apply_le_mul_apply_add_of_isPucci (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) : ∃ C : ℝ, 0 < C ∧ ∀ u f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPucciSub lam Lam f (ball 0 1) u → IsPucciSuper lam Lam f (ball 0 1) u →
      ContinuousOn f (ball 0 1) → (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ u x) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ y ∈
        ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (u y) +
          eLpNorm f d (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
  exists_apply_le_mul_apply_add_of_isPucci_unit hd hl hlL

/-- **The oscillation decays** by a fixed factor in the concentric ball of half the radius. -/
theorem exists_oscillation_le_of_isPucci {d : ℕ} (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ ∀ (u f : EuclideanSpace ℝ (Fin d) → ℝ) (e : ℝ)
      (x : EuclideanSpace ℝ (Fin d)) (r a b : ℝ), 0 < r → 0 ≤ e →
      IsPucciSub lam Lam f (ball x r) u → IsPucciSuper lam Lam f (ball x r) u →
      ContinuousOn f (ball x r) → eLpNorm f d (volume.restrict (ball x r)) ≤ ENNReal.ofReal e →
      (∀ z ∈ ball x r, a ≤ u z ∧ u z ≤ b) →
      ∀ z ∈ ball x (r / 2), ∀ w ∈ ball x (r / 2), u z - u w ≤ η * (b - a) + 2 * e * r := by
  obtain ⟨C, hC, hH⟩ := exists_apply_le_mul_apply_add_of_isPucci_ball hd hl hlL
  refine ⟨C / (C + 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
    fun u f e x r a b hr he hsub hsup hfc hfe hab z hz w hw ↦ ?_⟩
  have hball : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  -- Harnack for real numbers
  have key : ∀ v g : EuclideanSpace ℝ (Fin d) → ℝ, IsPucciSub lam Lam g (ball x r) v →
      IsPucciSuper lam Lam g (ball x r) v → ContinuousOn g (ball x r) →
      (∀ z ∈ ball x r, 0 ≤ v z) → eLpNorm g d (volume.restrict (ball x r)) ≤ ENNReal.ofReal e →
      ∀ z ∈ ball x (r / 2), ∀ w ∈ ball x (r / 2), v z ≤ C * (v w + r * e) := by
    intro v g hs hS hgc hv hg z hz w hw
    have hw0 := hv w (hball hw)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_add hw0 (by positivity), ENNReal.ofReal_mul hr.le]
    exact (hH v g x r hr hs hS hgc hv z hz w hw).trans (by gcongr)
  have h1 := key _ _ (hsup.const_sub hl hlL b) (hsub.const_sub hl hlL b) hfc.neg
    (fun z hz ↦ sub_nonneg.2 (hab z hz).2) ((eLpNorm_neg f d _).trans_le hfe) w hw z hz
  have h2 := key _ _ (hsub.affine hl hlL zero_le_one (-a)) (hsup.affine hl hlL zero_le_one (-a))
    (continuousOn_const.mul hfc) (fun z hz ↦ by linarith [(hab z hz).1])
    (by simpa only [one_mul] using hfe) z hz w hw
  have hz' := hab z (hball hz)
  have hw' := hab w (hball hw)
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hr.le he]

/-- **Interior Hölder estimate** for solutions of the Pucci inequalities. -/
theorem holder_isPucci (d : ℕ) (hd : 0 < d) {lam Lam : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ u f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPucciSub lam Lam f (ball 0 1) u → IsPucciSuper lam Lam f (ball 0 1) u →
      ContinuousOn f (ball 0 1) → ∀ M :
        ℝ, (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, |u x| ≤ M) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ y ∈
        ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ENNReal.ofReal |u x - u y| ≤ ENNReal.ofReal (C * dist x y ^ α) *
          (ENNReal.ofReal M + eLpNorm f d
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  obtain ⟨η, hη0, hη1, hosc⟩ := exists_oscillation_le_of_isPucci hd hl hlL
  obtain ⟨α, C, hα, hC, hiter⟩ := exists_abs_sub_le_rpow_of_oscillation_decay (θ := 1 / 2)
    (by norm_num) (by norm_num) hη0 hη1 one_pos
  refine ⟨α, C * 2 ^ α, hα, by positivity, fun u f hsub hsup hfc M hM x hx y hy ↦ ?_⟩
  set F := eLpNorm f d (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (mem_ball_self one_pos))
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hρ : 0 < dist x y := dist_pos.2 hxy
  rcases eq_or_ne F ⊤ with hF | hF
  · rw [hF, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hball : ∀ r ≤ 1 / 2, ball x r ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := fun r hr ↦
    ball_subset_ball' (by linarith [mem_ball.1 hx])
  have h1 := hiter u (ball x) (1 / 2) (2 * F.toReal) M (dist x y) x y (by norm_num)
    (by positivity) dist_nonneg (fun _ _ _ _ h ↦ ball_subset_ball h)
    (fun z hz ↦ hM z (hball _ le_rfl hz)) (hM y (ball_subset_ball (by norm_num) hy))
    (fun r hr ↦ mem_ball_self hr.1) (fun r _ h ↦ by rwa [mem_ball, dist_comm])
    fun r hr a b hab ↦ by
      have h := hball r hr.2
      rw [one_div_mul_eq_div, Real.rpow_one]
      exact hosc u f F.toReal x r a b hr.1 ENNReal.toReal_nonneg (hsub.mono h) (hsup.mono h)
        (hfc.mono h) ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ h)).trans_eq
          (ENNReal.ofReal_toReal hF).symm) hab
  rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_add hM0 ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h1.trans_eq ?_)
  rw [Real.rpow_one, div_div_eq_mul_div, div_one, mul_comm _ (2 : ℝ),
    Real.mul_rpow two_pos.le dist_nonneg]
  ring

end EllipticRegularity

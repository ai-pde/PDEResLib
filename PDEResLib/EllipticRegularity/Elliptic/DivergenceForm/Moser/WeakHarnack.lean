import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Boundedness
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Crossover
import PDEResLib.EllipticRegularity.Elliptic.Energy.Euclidean.SmallBalls

/-!
# The weak Harnack inequality by Moser's method

For a nonnegative weak supersolution `u` of `−∇·(A ∇u) + b·∇u ≥ 0`, the averages of `u^ε` over
`B_{σR}` are bounded by the infimum of `u`, for every `ε < d / (d − 2)`. This range is sharp, as the
fundamental solution `|x|^{2−d}` of the Laplace equation shows. For `d ≤ 2` all `ε < ∞` are allowed.

## Main results

* `Moser.exists_local_weakHarnack`: the inequality for a small power, on a small ball.
* `Moser.exists_weakHarnack_of_isWeakSupersolution`: the **weak Harnack inequality**
  `(⨍_{B_{σR}} u^ε)^{1/ε} ≤ C u(y)` for almost every `y ∈ B_{σR}`, for `(d − 2) ε < d`.

## Implementation notes

The negative power `u^{−p/2}` is a subsolution, so Moser's iteration bounds `u^{−p}` by its average.
The crossover estimate turns this into a bound of the average of `u^p`. Chains of small balls give
the inequality for `u^p` on `B_{σR}`, and finitely many reverse Hölder inequalities raise the
exponent from `p` to `ε`. The supersolution is first assumed to be at least `a > 0`, with constants
that do not depend on `a`.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.,
  1961.
* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math., 1967.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Theorem 8.18.
-/

open MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib BMO

namespace Moser

/-- The average over a ball is bounded by the average over the cube around it. -/
private theorem setLAverage_ball_le_cube (d : ℕ+) : ∃ K : ℝ, 0 < K ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) (h : ℝ), 0 < h → ∀ g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
      ⨍⁻ y in ball x h, g y ∂volume ≤ ENNReal.ofReal K * ⨍⁻ y in cube x h, g y ∂volume := by
  have hw := volume_real_ball_pos d
  set w := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  refine ⟨2 ^ (d : ℕ) / w, by positivity, fun x h hh g ↦ ?_⟩
  have hV0 : volume (cube x h) ≠ 0 := (volume_cube_pos x hh).ne'
  have hVt : volume (cube x h) ≠ ⊤ := volume_cube_ne_top x h
  have hV : volume (cube x h) = ENNReal.ofReal (2 ^ (d : ℕ) / w) * volume (ball x h) := by
    rw [volume_cube x hh.le, volume_ball_eq x hh, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [setLAverage_eq, setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ y in ball x h, g y ≤ ∫⁻ y in cube x h, g y := lintegral_mono_set (ball_subset_cube x h)
    _ = (∫⁻ y in cube x h, g y) / volume (cube x h) *
          (ENNReal.ofReal (2 ^ (d : ℕ) / w) * volume (ball x h)) := by
        rw [← hV, ENNReal.div_mul_cancel hV0 hVt]
    _ = _ := by ring

/-- **The weak Harnack inequality for a small power on small balls**: there are `0 < p < 1` and `C`
such that `⨍_{B_ρ} u^p ≤ C u(y)^p` for almost every `y ∈ B_ρ(x)`, for every supersolution
`u ≥ a > 0` in the ball of radius `6 d ρ` around `x`. -/
theorem exists_local_weakHarnack (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ p C : ℝ, 0 < p ∧ p < 1 ∧ 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B ρ a : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSupersolution ⟨ball x (3 * d * (2 * ρ)), isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x (3 * d * (2 * ρ)), isOpen_ball⟩ lam Lam B A b →
      B * (3 * d * (2 * ρ)) ≤ κ → 0 < a →
      (∀ᵐ y ∂volume.restrict (ball x (3 * d * (2 * ρ))), a ≤ u y) → 0 < ρ →
      ∀ᵐ y ∂volume.restrict (ball x ρ),
        ⨍⁻ y' in ball x ρ, ENNReal.ofReal (u y') ^ p ∂volume ≤
          ENNReal.ofReal C * ENNReal.ofReal (u y) ^ p := by
  obtain ⟨p, C₂, hp0, hp1, hC₂, hcross⟩ :=
    exists_lintegral_rpow_mul_lintegral_rpow_neg_le d hlam Lam κ
  obtain ⟨C₁, hC₁, hsup⟩ := exists_ae_rpow_two_le d hlam Lam κ
  obtain ⟨K, hK, hcube⟩ := setLAverage_ball_le_cube d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast d.pos
  refine ⟨p, 2 ^ (d : ℕ) * K * (C₂ * (C₁ * K)), hp0, hp1, by positivity,
    fun {A b u B ρ a x} hu hA hκ ha hua hρ ↦ ?_⟩
  have hh : 0 < 2 * ρ := by positivity
  have hsub : ball x (2 * ρ) ⊆ ball x (3 * d * (2 * ρ)) := ball_subset_ball (by nlinarith)
  -- `u^{−p/2}` is a subsolution
  set q := p / 2 with hq
  have hq0 : 0 < q := by positivity
  have hv : IsWeakSubsolution ⟨ball x (3 * d * (2 * ρ)), isOpen_ball⟩ A b 0 0
      fun y ↦ u y ^ (-q) := by
    refine hu.comp_antitone measure_ball_lt_top.ne hA.elliptic hA.aestronglyMeasurable_drift
      hA.drift_le hua (G := fun t ↦ t ^ (-q)) (g := fun t ↦ q * t ^ (-q - 1))
      (g' := fun t ↦ q * ((-q - 1) * t ^ (-q - 1 - 1)))
      (C := q * a ^ (-q - 1) + q * ((q + 1) * a ^ (-q - 1 - 1))) (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · exact (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne')).congr_deriv (by ring)
    · exact (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne')).const_mul q
    · exact continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.rpow_const
        fun t ht ↦ Or.inl (ha.trans_le ht).ne'))
    · have := ha.trans_le ht
      positivity
    · have h1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha ht (by linarith : -q - 1 ≤ 0)) hq0.le
      have h2 : 0 ≤ q * ((q + 1) * a ^ (-q - 1 - 1)) := by positivity
      linarith
    · have h0 : 0 < t := ha.trans_le ht
      have h1 : 0 ≤ q * ((q + 1) * t ^ (-q - 1 - 1)) := by positivity
      have h2 : q * ((-q - 1) * t ^ (-q - 1 - 1)) = -(q * ((q + 1) * t ^ (-q - 1 - 1))) := by ring
      exact h2.trans_le (neg_nonpos.2 h1)
    · have h0 : 0 < t := ha.trans_le ht
      have h1 : 0 ≤ q * ((q + 1) * t ^ (-q - 1 - 1)) := by positivity
      have h2 : 0 ≤ q * a ^ (-q - 1) := by positivity
      have h3 : q * ((q + 1) * t ^ (-q - 1 - 1)) ≤ q * ((q + 1) * a ^ (-q - 1 - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha ht (by linarith : -q - 1 - 1 ≤ 0)) (by positivity)) hq0.le
      rw [show q * ((-q - 1) * t ^ (-q - 1 - 1)) = -(q * ((q + 1) * t ^ (-q - 1 - 1))) by ring,
        abs_neg, abs_of_nonneg h1]
      linarith
  have hle : (⟨ball x (2 * ρ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
    ⟨ball x (3 * d * (2 * ρ)), isOpen_ball⟩ := hsub
  have h1 := hsup (hv.mono hle) (hA.mono hle)
    ((mul_le_mul_of_nonneg_left (by nlinarith) hA.bound_nonneg).trans hκ) hh
  rw [mul_div_cancel_left₀ ρ two_ne_zero] at h1
  have hvp : ∀ᵐ y ∂volume.restrict (ball x (2 * ρ)),
      ENNReal.ofReal (u y ^ (-q)) ^ (2 : ℝ) = ENNReal.ofReal (u y) ^ (-p) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hua] with y hy
    rw [← ENNReal.ofReal_rpow_of_pos (ha.trans_le hy), ← ENNReal.rpow_mul]
    congr 1
    rw [hq]
    ring
  have hsubρ : ball x ρ ⊆ ball x (2 * ρ) := ball_subset_ball (by linarith)
  set P := ⨍⁻ y in cube x (2 * ρ), ENNReal.ofReal (u y) ^ p ∂volume with hP
  set N := ⨍⁻ y in cube x (2 * ρ), ENNReal.ofReal (u y) ^ (-p) ∂volume with hN
  have hPN : P * N ≤ ENNReal.ofReal C₂ := hcross hu hA hκ ha hua hh
  filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hsubρ hvp,
    ae_restrict_of_ae_restrict_of_subset (hsubρ.trans hsub) hua] with y h2 h3 h4
  have h0 : 0 < u y := ha.trans_le h4
  have h5 : ENNReal.ofReal (u y) ^ (-p) ≤ ENNReal.ofReal (C₁ * K) * N := by
    rw [← h3, ENNReal.ofReal_mul hC₁.le, mul_assoc]
    refine h2.trans (mul_le_mul' le_rfl ?_)
    rw [setLAverage_eq, lintegral_congr_ae hvp, ← setLAverage_eq]
    exact hcube x _ hh _
  have hX0 : ENNReal.ofReal (u y) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 h0) ENNReal.ofReal_ne_top).ne'
  have hXt : ENNReal.ofReal (u y) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have h6 : P ≤ ENNReal.ofReal (C₂ * (C₁ * K)) * ENNReal.ofReal (u y) ^ p := by
    calc P = P * ENNReal.ofReal (u y) ^ (-p) * ENNReal.ofReal (u y) ^ p := by
          rw [mul_assoc, ENNReal.rpow_neg, ENNReal.inv_mul_cancel hX0 hXt, mul_one]
      _ ≤ P * (ENNReal.ofReal (C₁ * K) * N) * ENNReal.ofReal (u y) ^ p := by gcongr
      _ = P * N * ENNReal.ofReal (C₁ * K) * ENNReal.ofReal (u y) ^ p := by ring
      _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (C₁ * K) * ENNReal.ofReal (u y) ^ p := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hC₂.le]
  calc ⨍⁻ y' in ball x ρ, ENNReal.ofReal (u y') ^ p ∂volume
      ≤ ENNReal.ofReal (2 ^ (d : ℕ)) *
          ⨍⁻ y' in ball x (2 * ρ), ENNReal.ofReal (u y') ^ p ∂volume :=
        setLAverage_ball_le x hh (by linarith) (by linarith) _
    _ ≤ ENNReal.ofReal (2 ^ (d : ℕ)) * (ENNReal.ofReal K * P) := by
        gcongr
        exact hcube x _ hh _
    _ ≤ ENNReal.ofReal (2 ^ (d : ℕ)) * (ENNReal.ofReal K *
          (ENNReal.ofReal (C₂ * (C₁ * K)) * ENNReal.ofReal (u y) ^ p)) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-- The weak Harnack inequality for the power `ε` on the ball `B_{σR}`, with the constant `C`, for
supersolutions that are bounded from below by a positive constant. -/
private def WeakHarnackAt (d : ℕ+) (lam Lam κ ε σ C : ℝ) : Prop :=
  ∀ {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {B R a : ℝ} {x : EuclideanSpace ℝ (Fin d)},
    IsWeakSupersolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
    IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < a →
    (∀ᵐ y ∂volume.restrict (ball x R), a ≤ u y) → 0 < R →
    ∀ᵐ y ∂volume.restrict (ball x (σ * R)),
      ⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (u y') ^ ε ∂volume ≤
        ENNReal.ofReal C * ENNReal.ofReal (u y) ^ ε

/-- The weak Harnack inequality for a small power on all balls `B_{σR}`. -/
private theorem exists_weakHarnackAt_small (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) :
    ∃ p : ℝ, 0 < p ∧ ∀ σ : ℝ, 0 < σ → σ < 1 →
      ∃ C : ℝ, 0 < C ∧ WeakHarnackAt d lam Lam κ p σ C := by
  obtain ⟨p, C₁, hp0, hp1, hC₁, hloc⟩ := exists_local_weakHarnack d hlam Lam κ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast d.pos
  set θ := min 1 ((C₁ * 2 ^ (d : ℕ))⁻¹ ^ (1 / p)) with hθ
  have hθ0 : 0 < θ := by positivity
  refine ⟨p, hp0, fun σ hσ hσ1 ↦ ?_⟩
  obtain ⟨C, hC, hsmall⟩ := exists_weakHarnack_of_small_balls (d : ℕ) (Λ := 12 * d) hp0 hC₁
    (by positivity) hθ0 (min_le_left _ _) hσ hσ1
  refine ⟨C ^ p, by positivity, fun {A b u B R a x} hu hA hκ ha hua hR ↦ ?_⟩
  -- the local estimate on the balls that are used
  have hlocal (z : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (hρ : 0 < ρ)
      (hsub : ball z (3 * d * (2 * ρ)) ⊆ ball x R) := by
    have hle : (⟨ball z (3 * d * (2 * ρ)), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
      ⟨ball x R, isOpen_ball⟩ := hsub
    exact hloc (hu.mono hle) (hA.mono hle) ((mul_le_mul_of_nonneg_left
      (radius_le_of_ball_subset hR hsub) hA.bound_nonneg).trans hκ) ha
      (ae_restrict_of_ae_restrict_of_subset hsub hua) hρ
  have h1 := hsmall x R hR u 0 le_rfl (hua.mono fun y hy ↦ ha.le.trans hy)
    (fun z ρ hρ hsub t ht _ hpos ↦ ?_) (fun z z' ρ hρ hsub T hzz hT _ hv ↦ ?_)
  · -- the conclusion
    have hsub : ball x (σ * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
    have hua' := ae_restrict_of_ae_restrict_of_subset hsub hua
    filter_upwards [h1, hua'] with y h2 h3
    have h0 : 0 < u y := ha.trans_le h3
    have h4 := ENNReal.rpow_le_rpow h2 hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one, add_zero,
      ENNReal.ofReal_mul hC.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_pos hC] at h4
    refine le_of_eq_of_le ?_ h4
    rw [setLAverage_eq, setLAverage_eq]
    congr 1
    refine lintegral_congr_ae (hua'.mono fun z hz ↦ ?_)
    exact ENNReal.ofReal_rpow_of_pos (ha.trans_le hz)
  · -- the estimate on small balls
    have hsub' : ball z (3 * d * (2 * ρ)) ⊆ ball x R :=
      (ball_subset_ball (by nlinarith)).trans hsub
    have h2 := hlocal z ρ hρ hsub'
    have hsubρ : ball z ρ ⊆ ball x R := (ball_subset_ball (by nlinarith)).trans hsub
    have hua' := ae_restrict_of_ae_restrict_of_subset hsubρ hua
    obtain ⟨y, hy, hyt⟩ : ∃ y, (⨍⁻ y' in ball z ρ, ENNReal.ofReal (u y') ^ p ∂volume ≤
        ENNReal.ofReal C₁ * ENNReal.ofReal (u y) ^ p) ∧ u y ≤ t := by
      by_contra hcon
      push Not at hcon
      refine hpos.ne' (measure_mono_null (fun y hy ↦ ?_)
        (ae_iff.1 ((ae_restrict_iff' measurableSet_ball).1 h2)))
      intro hy'
      exact absurd hy.2 (not_le.2 (hcon y (hy' hy.1)))
    have hV0 : volume (ball z ρ) ≠ 0 := (measure_ball_pos _ _ hρ).ne'
    rw [setLAverage_eq, ENNReal.div_le_iff hV0 measure_ball_lt_top.ne] at hy
    calc ∫⁻ y in ball z ρ, ENNReal.ofReal (u y ^ p)
        = ∫⁻ y in ball z ρ, ENNReal.ofReal (u y) ^ p :=
          lintegral_congr_ae (hua'.mono fun y' hy' ↦
            (ENNReal.ofReal_rpow_of_pos (ha.trans_le hy')).symm)
      _ ≤ _ := hy
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal t ^ p * volume (ball z ρ) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_mul hC₁.le]
  · -- lower bounds pass to neighboring balls
    have h2ρ : 0 < 2 * ρ := by positivity
    have h2 := hlocal z (2 * ρ) h2ρ (by
      rwa [show 3 * (d : ℝ) * (2 * (2 * ρ)) = 12 * d * ρ by ring])
    have hsubz : ball z' ρ ⊆ ball z (2 * ρ) := ball_subset_ball' (by linarith)
    have hsubx : ball z (2 * ρ) ⊆ ball x R := (ball_subset_ball (by nlinarith)).trans hsub
    have h3 : ENNReal.ofReal (T ^ p) ≤ ENNReal.ofReal (2 ^ (d : ℕ)) *
        ⨍⁻ y in ball z (2 * ρ), ENNReal.ofReal (u y) ^ p ∂volume := by
      refine le_trans ?_ (setLAverage_ball_le z h2ρ (r := ρ) (by linarith) (by linarith) _)
      have hV0 : volume (ball z ρ) ≠ 0 := (measure_ball_pos _ _ hρ).ne'
      rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl measure_ball_lt_top.ne),
        ← setLIntegral_const]
      refine lintegral_mono_ae (hv.mono fun y hy ↦ ?_)
      rw [← ENNReal.ofReal_rpow_of_pos hT]
      gcongr
    refine ae_restrict_of_ae_restrict_of_subset hsubz ?_
    filter_upwards [h2, ae_restrict_of_ae_restrict_of_subset hsubx hua] with y h4 h5
    have h0 : 0 < u y := ha.trans_le h5
    have h6 : T ^ p ≤ C₁ * 2 ^ (d : ℕ) * u y ^ p := by
      have h7 := h3.trans (mul_le_mul' le_rfl h4)
      rw [ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.ofReal_mul hC₁.le,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
      linarith
    have h7 : ((C₁ * 2 ^ (d : ℕ))⁻¹ ^ (1 / p) * T) ^ p ≤ u y ^ p := by
      rw [Real.mul_rpow (by positivity) hT.le, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hp0.ne', Real.rpow_one, inv_mul_le_iff₀ (by positivity)]
      exact h6
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le).trans
      ((Real.rpow_le_rpow_iff (by positivity) h0.le hp0).1 h7)

/-- The weak Harnack inequality passes to smaller powers. -/
private theorem WeakHarnackAt.mono_exponent {d : ℕ+} {lam Lam κ p σ C q : ℝ} (hC : 0 < C)
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hσ : 0 < σ) (hσ1 : σ < 1) (h : WeakHarnackAt d lam Lam κ p σ C) :
    WeakHarnackAt d lam Lam κ q σ (1 + C) := by
  intro A b u B R a x hu hA hκ ha hua hR
  have hsub : ball x (σ * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hV0 : volume (ball x (σ * R)) ≠ 0 := (measure_ball_pos _ _ (by positivity)).ne'
  have hVt : volume (ball x (σ * R)) ≠ ⊤ := measure_ball_lt_top.ne
  filter_upwards [h hu hA hκ ha hua hR, ae_restrict_of_ae_restrict_of_subset hsub hua] with y h1 h2
  set t := ENNReal.ofReal (u y) with ht
  have ht0 : t ≠ 0 := (ENNReal.ofReal_pos.2 (ha.trans_le h2)).ne'
  have htt : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt (f : ℝ≥0∞) : f ^ q ≤ t ^ q + t ^ (q - p) * f ^ p := by
    rcases le_total f t with hft | hft
    · exact (ENNReal.rpow_le_rpow hft hq0).trans le_self_add
    · refine le_trans ?_ le_add_self
      have hf0 : f ≠ 0 := ne_bot_of_le_ne_bot ht0 hft
      rcases eq_or_ne f ⊤ with rfl | hf
      · rcases hqp.eq_or_lt with rfl | hqp'
        · simp
        · rw [ENNReal.top_rpow_of_pos (hq0.trans_lt hqp'), ENNReal.mul_top
            (ENNReal.rpow_pos (pos_iff_ne_zero.2 ht0) htt).ne']
          exact le_top
      · calc f ^ q = f ^ (q - p) * f ^ p := by
              rw [← ENNReal.rpow_add _ _ hf0 hf, sub_add_cancel]
          _ ≤ _ := by
              gcongr ?_ * _
              rw [← neg_sub p q, ENNReal.rpow_neg, ENNReal.rpow_neg]
              exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hft (by linarith))
  have htr : t ^ (q - p) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero ht0 htt
  calc ⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (u y') ^ q ∂volume
      ≤ ⨍⁻ y' in ball x (σ * R), (t ^ q + t ^ (q - p) * ENNReal.ofReal (u y') ^ p) ∂volume := by
        rw [setLAverage_eq, setLAverage_eq]
        exact ENNReal.div_le_div_right (lintegral_mono fun y' ↦ hpt _) _
    _ = t ^ q + t ^ (q - p) * ⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (u y') ^ p ∂volume := by
        rw [setLAverage_eq, lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ htr, ENNReal.add_div, ENNReal.mul_div_cancel_right hV0 hVt,
          mul_div_assoc, ← setLAverage_eq]
    _ ≤ t ^ q + t ^ (q - p) * (ENNReal.ofReal C * t ^ p) := by gcongr
    _ = t ^ q + ENNReal.ofReal C * (t ^ (q - p) * t ^ p) := by ring
    _ = _ := by
        rw [← ENNReal.rpow_add _ _ ht0 htt, sub_add_cancel, ENNReal.ofReal_add zero_le_one hC.le,
          ENNReal.ofReal_one, add_mul, one_mul]

/-- The weak Harnack inequality passes to smaller balls. -/
private theorem WeakHarnackAt.mono_radius {d : ℕ+} {lam Lam κ p σ σ' C : ℝ} (hσ : 0 < σ)
    (hσσ : σ ≤ σ') (h : WeakHarnackAt d lam Lam κ p σ' C) :
    WeakHarnackAt d lam Lam κ p σ ((σ' / σ) ^ (d : ℕ) * C) := by
  intro A b u B R a x hu hA hκ ha hua hR
  have hσ' : 0 < σ' := hσ.trans_le hσσ
  have hsub : ball x (σ * R) ⊆ ball x (σ' * R) := ball_subset_ball (by gcongr)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h hu hA hκ ha hua hR)] with y hy
  refine (setLAverage_ball_le_of_subset (by positivity) (by positivity) hsub _).trans ?_
  rw [mul_div_mul_right _ _ hR.ne', ENNReal.ofReal_mul (by positivity), mul_assoc]
  gcongr

/-- **Raising the exponent**: the weak Harnack inequality for `q < 1` on `B_{σ'R}` gives the
inequality for `q P / 2` on `B_{σR}`. -/
private theorem WeakHarnackAt.raise {d : ℕ+} {P : ℝ≥0} (hP : 1 ≤ P)
    (hPd : 1 / 2 - 1 / (d : ℝ) < 1 / (P : ℝ)) {lam : ℝ} (hlam : 0 < lam) {Lam κ q σ σ' C : ℝ}
    (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1) (hσ : 1 / 2 ≤ σ) (hσσ : σ < σ') (hσ1 : σ' < 1)
    (h : WeakHarnackAt d lam Lam κ q σ' C) :
    ∃ C' : ℝ, 0 < C' ∧ WeakHarnackAt d lam Lam κ (q * (P / 2)) σ C' := by
  obtain ⟨K, hK, hRH⟩ := exists_reverse_holder_of_isWeakSupersolution d hP hPd hlam Lam κ
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le one_pos (by exact_mod_cast hP)
  have hσ0 : 0 < σ := by linarith
  have hσ'0 : 0 < σ' := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hδ : 0 < σ' - σ := by linarith
  set M := K / (1 - q) ^ 2 * (σ' / (σ' - σ)) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨(M * C) ^ ((P : ℝ) / 2), by positivity, ?_⟩
  intro A b u B R a x hu hA hκ ha hua hR
  have hle : (⟨ball x (σ' * R), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
    ⟨ball x R, isOpen_ball⟩ := ball_subset_ball (by nlinarith)
  have hsub : ball x (σ * R) ⊆ ball x (σ' * R) := ball_subset_ball (by gcongr)
  have h1 := hRH (hu.mono hle) (hA.mono hle)
    ((mul_le_mul_of_nonneg_left (by nlinarith) hA.bound_nonneg).trans hκ) ha
    (ae_restrict_of_ae_restrict_of_subset hle hua) hq0 hq1 (by positivity) (ρ := σ * R)
    (by nlinarith) (by gcongr)
  rw [← sub_mul, mul_div_mul_right _ _ hR.ne', ← hM] at h1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h hu hA hκ ha hua hR)] with y hy
  have h2 := ENNReal.rpow_le_rpow (h1.trans (mul_le_mul' le_rfl hy))
    (by positivity : 0 ≤ (P : ℝ) / 2)
  rw [← ENNReal.rpow_mul, show 2 / (P : ℝ) * (P / 2) = 1 by field_simp, ENNReal.rpow_one,
    ← mul_assoc, ← ENNReal.ofReal_mul hM0.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.rpow_mul] at h2
  exact h2

/-- The weak Harnack inequality for all powers `ε` with `(d − 2) ε < d`, for supersolutions that are
bounded from below by a positive constant. -/
private theorem exists_weakHarnackAt (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hεd : ((d : ℝ) - 2) * ε < d) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ WeakHarnackAt d lam Lam κ ε σ C := by
  obtain ⟨p, hp, hsmall⟩ := exists_weakHarnackAt_small d hlam Lam κ
  obtain ⟨P, hP2, hεP, hPd⟩ := exists_sobolev_exponent d hεd
  have hP1 : 1 ≤ P := one_le_two.trans hP2.le
  have hP2' : (2 : ℝ) < P := by exact_mod_cast hP2
  set χ := (P : ℝ) / 2 with hχ
  have hχ1 : 1 < χ := by linarith
  have hχ0 : 0 < χ := by linarith
  -- induction on the number of steps
  have key (n : ℕ) : ∀ q, 0 < q → q < χ → q ≤ p * χ ^ n → ∀ σ, 1 / 2 ≤ σ → σ < 1 →
      ∃ C : ℝ, 0 < C ∧ WeakHarnackAt d lam Lam κ q σ C := by
    induction n with
    | zero =>
      intro q hq _ hqp σ hσ hσ1
      obtain ⟨C, hC, h⟩ := hsmall σ (by linarith) hσ1
      rw [pow_zero, mul_one] at hqp
      exact ⟨1 + C, by positivity, h.mono_exponent hC hq.le hqp (by linarith) hσ1⟩
    | succ n ih =>
      intro q hq hqχ hqp σ hσ hσ1
      have hq1 : q / χ < 1 := (div_lt_one hχ0).2 hqχ
      obtain ⟨C, hC, h⟩ := ih (q / χ) (by positivity) (hq1.trans hχ1) (by
        rw [div_le_iff₀ hχ0]
        exact hqp.trans_eq (by ring)) ((σ + 1) / 2) (by linarith) (by linarith)
      have h1 := h.raise hP1 hPd hlam hC (by positivity) hq1 hσ (by linarith) (by linarith)
      rwa [← hχ, div_mul_cancel₀ q hχ0.ne'] at h1
  obtain ⟨n, hn⟩ :=
    (((tendsto_pow_atTop_atTop_of_one_lt hχ1).const_mul_atTop hp).eventually_ge_atTop ε).exists
  obtain ⟨C, hC, h⟩ := key n ε hε (by linarith) hn (max σ (1 / 2)) (le_max_right _ _)
    (max_lt hσ1 (by norm_num))
  have hm : 0 < max σ (1 / 2) := lt_max_of_lt_left hσ
  exact ⟨_, by positivity, h.mono_radius hσ (le_max_left _ _)⟩

/-- **The weak Harnack inequality, by Moser's method**: let `u ≥ 0` be a weak supersolution of
`−∇·(A ∇u) + b·∇u ≥ 0` in `B_R(x)`, let `ε > 0` with `(d − 2) ε < d`, and let `0 < σ < 1`. Then
`(⨍_{B_{σR}} u^ε)^{1/ε} ≤ C u(y)` for almost every `y ∈ B_{σR}(x)`. The constant depends on `d`,
`lam`, `Lam`, `κ`, `ε`, `σ`, where `κ` is a bound of `B R`. -/
theorem exists_weakHarnack_of_isWeakSupersolution (d : ℕ+) {lam : ℝ} (hlam : 0 < lam) (Lam κ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hεd : ((d : ℝ) - 2) * ε < d) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {B R : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      IsWeakSupersolution ⟨ball x R, isOpen_ball⟩ A b 0 0 u →
      IsEllipticWithDrift ⟨ball x R, isOpen_ball⟩ lam Lam B A b → B * R ≤ κ → 0 < R →
      (∀ᵐ y ∂volume.restrict (ball x R), 0 ≤ u y) →
      ∀ᵐ y ∂volume.restrict (ball x (σ * R)),
        (⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal (C * u y) := by
  obtain ⟨C, hC, h⟩ := exists_weakHarnackAt d hlam Lam κ hε hεd hσ hσ1
  refine ⟨C ^ (1 / ε), by positivity, fun {A b u B R x} hu hA hκ hR hu0 ↦ ?_⟩
  have hsub : ball x (σ * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hu0' := ae_restrict_of_ae_restrict_of_subset hsub hu0
  set I := ⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (u y' ^ ε) ∂volume with hI
  have key (n : ℕ) : ∀ᵐ y ∂volume.restrict (ball x (σ * R)),
      I ^ (1 / ε) ≤ ENNReal.ofReal (C ^ (1 / ε) * (u y + 1 / (n + 1 : ℝ))) := by
    have hδ : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have h1 := h (hu.sub_const measure_ball_lt_top.ne (-(1 / (n + 1 : ℝ)))) hA hκ hδ
      (hu0.mono fun y hy ↦ by linarith) hR
    filter_upwards [h1, hu0'] with y h2 h3
    have h4 : I ≤ ENNReal.ofReal C * ENNReal.ofReal (u y - -(1 / (n + 1 : ℝ))) ^ ε := by
      refine le_trans ?_ h2
      rw [hI, setLAverage_eq, setLAverage_eq]
      refine ENNReal.div_le_div_right (lintegral_mono_ae (hu0'.mono fun z hz ↦ ?_)) _
      rw [← ENNReal.ofReal_rpow_of_nonneg hz hε.le]
      gcongr
      linarith
    refine (ENNReal.rpow_le_rpow h4 (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hε.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hC,
      ← ENNReal.ofReal_mul (by positivity), sub_neg_eq_add]
  filter_upwards [ae_all_iff.2 key] with y hy
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C ^ (1 / ε) * (u y + 1 / (n + 1 : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal (C ^ (1 / ε) * (u y + 0)))) :=
    ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (u y)).const_mul _)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hy

end Moser

end EllipticRegularity

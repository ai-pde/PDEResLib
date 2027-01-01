import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Boundedness
import PDEResLib.EllipticRegularity.Elliptic.DivergenceForm.Moser.Crossover
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.SmallBalls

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
  refine ⟨2 ^ (d : ℕ) / volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1), by positivity,
    fun x h hh g ↦ setLAverage_le_mul_of_subset (ball_subset_cube x h) (volume_cube_ne_top x h)
      (le_of_eq ?_) g⟩
  rw [volume_cube x hh.le, volume_ball_eq x hh, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- **Negative powers of supersolutions**: if `u ≥ a > 0` is a weak supersolution of
`−∇·(A ∇u) + b·∇u ≥ 0`, then `u^{−q}` is a weak subsolution for `q > 0`. -/
theorem _root_.EllipticRegularity.IsWeakSupersolution.rpow_neg {d : ℕ+}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam B a q : ℝ} (hu : IsWeakSupersolution Ω A b 0 0 u)
    (hA : IsEllipticWithDrift Ω lam Lam B A b) (ha : 0 < a)
    (hua : ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), a ≤ u y) (hq : 0 < q) :
    IsWeakSubsolution Ω A b 0 0 fun y ↦ u y ^ (-q) := by
  have hpow {t r : ℝ} (ht : a ≤ t) (hr : r ≤ 0) : 0 ≤ t ^ r ∧ t ^ r ≤ a ^ r :=
    ⟨Real.rpow_nonneg (ha.le.trans ht) _, Real.rpow_le_rpow_of_nonpos ha ht hr⟩
  have hder {t : ℝ} (ht : a ≤ t) (r : ℝ) :=
    Real.hasDerivAt_rpow_const (p := r) (Or.inl (ha.trans_le ht).ne')
  refine hu.comp_antitone hΩ hA.elliptic hA.aestronglyMeasurable_drift
    hA.drift_le hua (G := fun t ↦ t ^ (-q)) (g := fun t ↦ q * t ^ (-q - 1))
    (g' := fun t ↦ -(q * (q + 1)) * t ^ (-q - 1 - 1))
    (C := q * a ^ (-q - 1) + q * (q + 1) * a ^ (-q - 1 - 1))
    (fun t ht ↦ (hder ht _).congr_deriv (by ring))
    (fun t ht ↦ ((hder ht _).const_mul q).congr_deriv (by ring))
    (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ha.trans_le ht).ne'))
    (fun t ht ↦ mul_nonneg hq.le (hpow ht (by linarith)).1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_)
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hpow ht (by linarith)).2 hq.le)
      (by positivity)
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (hpow ht (by linarith)).1
  · rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (hpow ht (by linarith)).1]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (hpow ht (by linarith)).2 (by positivity))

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
  refine ⟨p, 2 ^ (d : ℕ) * (K * (C₂ * (C₁ * K))), hp0, hp1, by positivity,
    fun {A b u B ρ a x} hu hA hκ ha hua hρ ↦ ?_⟩
  have hh : 0 < 2 * ρ := by positivity
  have hsub : ball x (2 * ρ) ⊆ ball x (3 * d * (2 * ρ)) := ball_subset_ball (by nlinarith)
  have hsubρ : ball x ρ ⊆ ball x (2 * ρ) := ball_subset_ball (by linarith)
  have hle : (⟨ball x (2 * ρ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
    ⟨ball x (3 * d * (2 * ρ)), isOpen_ball⟩ := hsub
  -- local boundedness of the subsolution `u^{−p/2}`
  have h1 := hsup ((hu.rpow_neg measure_ball_lt_top.ne hA ha hua (half_pos hp0)).mono hle)
    (hA.mono hle) ((mul_le_mul_of_nonneg_left (by nlinarith) hA.bound_nonneg).trans hκ) hh
  rw [mul_div_cancel_left₀ ρ two_ne_zero] at h1
  have hvp : ∀ᵐ y ∂volume.restrict (ball x (2 * ρ)),
      ENNReal.ofReal (u y ^ (-(p / 2))) ^ (2 : ℝ) = ENNReal.ofReal (u y) ^ (-p) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hua] with y hy
    rw [← ENNReal.ofReal_rpow_of_pos (ha.trans_le hy), ← ENNReal.rpow_mul, neg_mul,
      div_mul_cancel₀ _ two_ne_zero]
  set P := ⨍⁻ y in cube x (2 * ρ), ENNReal.ofReal (u y) ^ p ∂volume
  set N := ⨍⁻ y in cube x (2 * ρ), ENNReal.ofReal (u y) ^ (-p) ∂volume
  have hPN : P * N ≤ ENNReal.ofReal C₂ := hcross hu hA hκ ha hua hh
  filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hsubρ hvp,
    ae_restrict_of_ae_restrict_of_subset (hsubρ.trans hsub) hua] with y h2 h3 h4
  set X := ENNReal.ofReal (u y) ^ p with hX
  have hX0 : X ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (ha.trans_le h4)) ENNReal.ofReal_ne_top).ne'
  have hXt : X ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have h5 : X⁻¹ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal K * N) := by
    rw [hX, ← ENNReal.rpow_neg, ← h3]
    refine h2.trans (mul_le_mul' le_rfl ?_)
    rw [setLAverage_eq, lintegral_congr_ae hvp, ← setLAverage_eq]
    exact hcube x _ hh _
  have h6 : P ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * ENNReal.ofReal K) * X := by
    calc P = P * X⁻¹ * X := by rw [mul_assoc, ENNReal.inv_mul_cancel hX0 hXt, mul_one]
      _ ≤ P * (ENNReal.ofReal C₁ * (ENNReal.ofReal K * N)) * X := by gcongr
      _ = P * N * (ENNReal.ofReal C₁ * ENNReal.ofReal K) * X := by ring
      _ ≤ _ := by gcongr
  refine ((setLAverage_ball_le x hh (by linarith) (by linarith) _).trans (mul_le_mul' le_rfl
    ((hcube x _ hh _).trans (mul_le_mul' le_rfl h6)))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul hC₂.le,
    ENNReal.ofReal_mul hC₁.le]
  ring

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
      (⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (u y') ^ ε ∂volume) ^ (1 / ε) ≤
        ENNReal.ofReal (C * u y)

/-- **Lower bounds pass to the double ball**: if `⨍_{B_{2ρ}(z)} u^p ≤ C₁ u(y)^p` for almost every
`y ∈ B_{2ρ}(z)` and `u ≥ T` on `B_ρ(z)`, then `u ≥ (2^d C₁)^{−1/p} T` on `B_{2ρ}(z)`. -/
private theorem ae_mul_le_of_laverage_le {d : ℕ+} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {p C₁ T ρ : ℝ} {z : EuclideanSpace ℝ (Fin d)} (hp0 : 0 < p) (hC₁ : 0 < C₁) (hT : 0 < T)
    (hρ : 0 < ρ) (hu : ∀ᵐ y ∂volume.restrict (ball z (2 * ρ)), 0 < u y)
    (h : ∀ᵐ y ∂volume.restrict (ball z (2 * ρ)), ⨍⁻ y' in ball z (2 * ρ),
      ENNReal.ofReal (u y') ^ p ∂volume ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (u y) ^ p)
    (hv : ∀ᵐ y ∂volume.restrict (ball z ρ), T ≤ u y) :
    ∀ᵐ y ∂volume.restrict (ball z (2 * ρ)), (C₁ * 2 ^ (d : ℕ))⁻¹ ^ (1 / p) * T ≤ u y := by
  have h3 : ENNReal.ofReal (T ^ p) ≤ ENNReal.ofReal (2 ^ (d : ℕ)) *
      ⨍⁻ y in ball z (2 * ρ), ENNReal.ofReal (u y) ^ p ∂volume := by
    refine le_trans ?_ (setLAverage_ball_le z (by positivity : 0 < 2 * ρ) (r := ρ)
      (by linarith) (by linarith) _)
    rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (Or.inl (measure_ball_pos _ _ hρ).ne')
      (Or.inl measure_ball_lt_top.ne), ← setLIntegral_const]
    refine lintegral_mono_ae (hv.mono fun y hy ↦ ?_)
    rw [← ENNReal.ofReal_rpow_of_pos hT]
    gcongr
  filter_upwards [h, hu] with y h4 h0
  have h7 := h3.trans (mul_le_mul' le_rfl h4)
  rw [ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.ofReal_mul hC₁.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
  refine (Real.rpow_le_rpow_iff (by positivity) h0.le hp0).1 ?_
  rw [Real.mul_rpow (by positivity) hT.le, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **The integral over a ball in terms of a level**: if `⨍_{B_ρ(z)} u^p ≤ C₁ u(y)^p` for almost
every `y ∈ B_ρ(z)` and `u ≤ t` on a subset of positive measure, then
`∫_{B_ρ(z)} u^p ≤ C₁ t^p |B_ρ|`. -/
private theorem setLIntegral_rpow_le_of_laverage_le {d : ℕ+} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {p C₁ t ρ : ℝ} {z : EuclideanSpace ℝ (Fin d)} (hp0 : 0 < p) (hC₁ : 0 < C₁) (ht : 0 < t)
    (hρ : 0 < ρ) (hu : ∀ᵐ y ∂volume.restrict (ball z ρ), 0 < u y)
    (h : ∀ᵐ y ∂volume.restrict (ball z ρ), ⨍⁻ y' in ball z ρ,
      ENNReal.ofReal (u y') ^ p ∂volume ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (u y) ^ p)
    (hpos : 0 < volume {y | y ∈ ball z ρ ∧ u y ≤ t}) :
    ∫⁻ y in ball z ρ, ENNReal.ofReal (u y ^ p) ≤
      ENNReal.ofReal (C₁ * t ^ p) * volume (ball z ρ) := by
  obtain ⟨y, ⟨-, hyt⟩, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae_restrict_of_subset (fun _ hy ↦ hy.1) h)
  rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos _ _ hρ).ne' measure_ball_lt_top.ne] at hy
  rw [lintegral_congr_ae (hu.mono fun y hy ↦ (ENNReal.ofReal_rpow_of_pos hy).symm),
    ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_rpow_of_pos ht]
  exact hy.trans (by gcongr)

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
  refine ⟨C, hC, fun {A b u B R a x} hu hA hκ ha hua hR ↦ ?_⟩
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
    filter_upwards [h1] with y h2
    rw [add_zero] at h2
    refine le_of_eq_of_le (congrArg (· ^ (1 / p)) (laverage_congr ?_)) h2
    exact (ae_restrict_of_ae_restrict_of_subset hsub hua).mono fun z hz ↦
      ENNReal.ofReal_rpow_of_pos (ha.trans_le hz)
  · -- the estimate on small balls
    have hsub' : ball z (3 * d * (2 * ρ)) ⊆ ball x R :=
      (ball_subset_ball (by nlinarith)).trans hsub
    have hsubρ : ball z ρ ⊆ ball x R := (ball_subset_ball (by nlinarith)).trans hsub
    exact setLIntegral_rpow_le_of_laverage_le hp0 hC₁ ht hρ
      ((ae_restrict_of_ae_restrict_of_subset hsubρ hua).mono fun y hy ↦ ha.trans_le hy)
      (hlocal z ρ hρ hsub') hpos
  · -- lower bounds pass to neighboring balls
    have h2ρ : 0 < 2 * ρ := by positivity
    have h2 := hlocal z (2 * ρ) h2ρ (by
      rwa [show 3 * (d : ℝ) * (2 * (2 * ρ)) = 12 * d * ρ by ring])
    have hsubz : ball z' ρ ⊆ ball z (2 * ρ) := ball_subset_ball' (by linarith)
    have hsubx : ball z (2 * ρ) ⊆ ball x R := (ball_subset_ball (by nlinarith)).trans hsub
    exact ae_restrict_of_ae_restrict_of_subset hsubz ((ae_mul_le_of_laverage_le hp0 hC₁ hT hρ
      ((ae_restrict_of_ae_restrict_of_subset hsubx hua).mono fun y hy ↦ ha.trans_le hy) h2
      hv).mono fun y hy ↦ (mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le).trans hy)

/-- The weak Harnack inequality passes to smaller powers. -/
private theorem WeakHarnackAt.mono_exponent {d : ℕ+} {lam Lam κ p σ C q : ℝ} (hq : 0 < q)
    (hqp : q ≤ p) (hσ1 : σ < 1) (h : WeakHarnackAt d lam Lam κ p σ C) :
    WeakHarnackAt d lam Lam κ q σ C := by
  intro A b u B R a x hu hA hκ ha hua hR
  have hsub : ball x (σ * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
  have : IsFiniteMeasure (volume.restrict (ball x (σ * R))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact (h hu hA hκ ha hua hR).mono fun y hy ↦ (laverage_rpow_le_laverage_rpow hq hqp
    (hu.1.aestronglyMeasurable.aemeasurable.mono_measure
      (Measure.restrict_mono hsub le_rfl)).ennreal_ofReal).trans hy

/-- The weak Harnack inequality passes to smaller balls. -/
private theorem WeakHarnackAt.mono_radius {d : ℕ+} {lam Lam κ p σ σ' C : ℝ} (hp : 0 < p)
    (hσ : 0 < σ) (hσσ : σ ≤ σ') (h : WeakHarnackAt d lam Lam κ p σ' C) :
    WeakHarnackAt d lam Lam κ p σ (((σ' / σ) ^ (d : ℕ)) ^ (1 / p) * C) := by
  intro A b u B R a x hu hA hκ ha hua hR
  have hσ' : 0 < σ' := hσ.trans_le hσσ
  have hsub : ball x (σ * R) ⊆ ball x (σ' * R) := ball_subset_ball (by gcongr)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h hu hA hκ ha hua hR)] with y hy
  refine (ENNReal.rpow_le_rpow (setLAverage_ball_le_of_subset (by positivity) (by positivity)
    hsub _) (by positivity)).trans ?_
  rw [mul_div_mul_right _ _ hR.ne', ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity), mul_assoc, ENNReal.ofReal_mul (by positivity)]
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
  refine ⟨M ^ (1 / q) * C, by positivity, ?_⟩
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
  have h2 := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / q)
  rw [← ENNReal.rpow_mul, show 2 / (P : ℝ) * (1 / q) = 1 / (q * (P / 2)) by field_simp,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos hM0] at h2
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
  exact h2.trans (mul_le_mul' le_rfl hy)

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
      exact ⟨C, hC, h.mono_exponent hq hqp hσ1⟩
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
  exact ⟨_, by positivity, h.mono_radius hε hσ (le_max_left _ _)⟩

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
  refine ⟨C, hC, fun {A b u B R x} hu hA hκ hR hu0 ↦ ?_⟩
  have hsub : ball x (σ * R) ⊆ ball x R := ball_subset_ball (by nlinarith)
  have hu0' := ae_restrict_of_ae_restrict_of_subset hsub hu0
  have key (n : ℕ) : ∀ᵐ y ∂volume.restrict (ball x (σ * R)),
      (⨍⁻ y' in ball x (σ * R), ENNReal.ofReal (u y' ^ ε) ∂volume) ^ (1 / ε) ≤
        ENNReal.ofReal (C * (u y + 1 / (n + 1 : ℝ))) := by
    have hδ : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    filter_upwards [h (hu.sub_const measure_ball_lt_top.ne (-(1 / (n + 1 : ℝ)))) hA hκ hδ
      (hu0.mono fun y hy ↦ by linarith) hR] with y h2
    rw [sub_neg_eq_add] at h2
    refine (ENNReal.rpow_le_rpow (laverage_mono_ae (hu0'.mono fun z hz ↦ ?_))
      (by positivity)).trans h2
    rw [← ENNReal.ofReal_rpow_of_nonneg hz hε.le]
    gcongr
    linarith
  filter_upwards [ae_all_iff.2 key] with y hy
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * (u y + 1 / (n + 1 : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal (C * (u y + 0)))) :=
    ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (u y)).const_mul _)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hy

end Moser

end EllipticRegularity

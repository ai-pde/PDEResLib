import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.GrazingWeight
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.CutoffIntegrability

/-!
# The second term of (4.5): AMSY (4.8), [9, Lemma 2.15] for the grazing kernel

AMSY, proof of Proposition 4.1, (4.5) and (4.8):
`⟨L_{Φ,b₂} h, h⟩ = ⟨µ^{-1/2} Q_{Φ,b₂}(µ, µ^{1/2} h), h⟩ + ⟨µ^{-1/2} Q_{Φ,b₂}(µ^{1/2} h, µ), h⟩` and
the second term is at most `C ‖θ² b₂‖ ‖µ^{1/103} h‖²` by AMUXY JFA (2012), Lemma 2.15 with `B`
replaced by `Φ b₂`. In the library's notation the first term is `-P(h)`, `P` the single-particle
form, and the second is minus the mixed pairing `X(h) = ½ ∫ B (q′⋆h′ - q⋆h)(q′h′⋆ - qh⋆)`
(`symmetricPerturbationPairing`), so (4.8) reads `P(h) ≤ D(h) + C ‖θ² b₂‖ ∫ ⟨v⟩^γ h²`, `D` the
linearized Dirichlet form.

The proof follows Lemma 2.15: at each angular cutoff the mixed pairing is an even Gaussian
remainder (the second-order Taylor term of `µ^{1/2}`, `≲ |v - v′|² e^{-(|v′|²+|v⋆|²)/80}`, the
`A₁`, `A₂` terms) plus the cancellation-kernel pairing (the `I₂` term,
`symmetricPerturbationPairing_mixed_eq_even_add_cancellation`). For `b₂` both are bounded by the
second moment `‖θ² b₂‖`; the Gaussian factors absorb `|v - v⋆|^{2+γ}`, so the weight is Gaussian
(Lemma 2.15's `µ^{1/103}`), and `∫ ⟨v⟩^γ h²` is used only as an upper bound.

## Main results

* `abs_evenMixedGaussianRemainder_le`: the pointwise remainder bound on forward collisions.
* `particleDirichletForm_grazing_le`: (4.8), `P(f) ≤ D(f) + E ‖θ² b₂‖ ∫ ⟨v⟩^γ f²`.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1
/-- The unit sphere centered at the origin of `Vel 3`. -/
local notation "S" => sphere (0 : Vel 3) 1
/-- Local notation for `Vel 3 × Vel 3`. -/
local notation "P" => Vel 3 × Vel 3
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel 3 => Real.sqrt (stdMaxwellian 3 v)

/-! ### The even Gaussian remainder -/

/-- If `‖σ‖ = 1`, then `⟪postVel v w σ - w, v - postVel v w σ⟫` vanishes. -/
private theorem postVel_sub_inner_displacement (v w σ : Vel 3) (hσ : ‖σ‖ = 1) :
    ⟪postVel v w σ - w, v - postVel v w σ⟫ = 0 := by
  have hA : postVel v w σ - w = (1 / 2 : ℝ) • ((v - w) + ‖v - w‖ • σ) := by
    rw [postVel_sub, postVel_zero]
  have hB : v - postVel v w σ = (1 / 2 : ℝ) • ((v - w) - ‖v - w‖ • σ) := by
    simp only [postVel]; module
  rw [hA, hB, real_inner_smul_left, real_inner_smul_right, inner_sub_right, inner_add_left,
    inner_add_left, real_inner_comm (‖v - w‖ • σ) (v - w), real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one]
  ring

/-- If `‖σ‖ = 1` and `0 ≤ ⟪v - w, σ⟫`, then the norm of `v - postVel v w σ` is bounded above by
the norm of `postVel v w σ - w`. -/
private theorem norm_displacement_le_postVel_sub' (v w σ : Vel 3) (hσ : ‖σ‖ = 1)
    (h : 0 ≤ ⟪v - w, σ⟫) : ‖v - postVel v w σ‖ ≤ ‖postVel v w σ - w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_rev, postVel_sub,
    postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq _ hσ, norm_postVel_zero_sq _ hσ]
  nlinarith [norm_nonneg (v - w)]

/-- **The even remainder of Lemma 2.15** on a forward collision:
`|R| ≤ A |v - v′|² e^{-(|v′|² + |v⋆|²)/80}`. -/
theorem exists_abs_evenMixedGaussianRemainder_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (v w σ : Vel 3), ‖σ‖ = 1 → 0 ≤ ⟪v - w, σ⟫ →
      |evenMixedGaussianRemainder ((v, w), (postVel v w σ, postVelStar v w σ))| ≤
        A * ‖v - postVel v w σ‖ ^ 2 * Real.exp (-(‖postVel v w σ‖ ^ 2 + ‖w‖ ^ 2) / 80) := by
  obtain ⟨A, hA, hbound⟩ := exists_abs_even_maxwellian_cross_sub_le 3
  refine ⟨A, hA, fun v w σ hσ hf => ?_⟩
  have h := hbound (postVel v w σ) w (v - postVel v w σ)
    (postVel_sub_inner_displacement v w σ hσ) (norm_displacement_le_postVel_sub' v w σ hσ hf)
  have hmin : min (‖v - postVel v w σ‖ ^ 2) 1 ≤ ‖v - postVel v w σ‖ ^ 2 := min_le_left _ _
  have h' : |evenMixedGaussianRemainder ((v, w), (postVel v w σ, postVelStar v w σ))| ≤
      A * min (‖v - postVel v w σ‖ ^ 2) 1 *
        Real.exp (-(‖postVel v w σ‖ ^ 2 + ‖w‖ ^ 2) / 80) := by
    simpa only [evenMixedGaussianRemainder, Real.sqrt_eq_rpow] using h
  refine h'.trans ?_
  gcongr

/-! ### The integrated remainder -/

/-- Assume `J.kin` is measurable, `J.ang` is measurable, and `J` is forward supported. Then for
almost every `x : Z` with respect to `J.collisionMeasure`, `⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫` is
nonnegative. -/
private theorem collisionMeasure_ae_forward' (J : CollisionKernel 3) (hk : Measurable J.kin)
    (hb : Measurable J.ang) (hf : IsForwardSupported J) :
    ∀ᵐ x : Z ∂J.collisionMeasure, 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ := by
  let U (x : Z) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  have hU : Measurable U := (J.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hbase : ∀ᵐ x ∂((volume.prod volume).prod (sphereMeasure 3)),
      U x ≠ 0 → 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ := by
    refine Filter.Eventually.of_forall fun x hx => le_of_not_gt fun hneg => hx ?_
    have hh : J.ang (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖) = 0 :=
      hf.ang_div_norm_eq_zero_of_inner_neg (norm_eq_of_mem_sphere x.2) hneg
    simp only [U, CollisionKernel.B, hh, mul_zero, ENNReal.ofReal_zero]
  exact (ae_withDensity_iff hU).mpr hbase

/-- `(1 + x)³ e^{-x²/c} ≤ 8 + 8c²` for `x ≥ 0`. -/
private theorem one_add_pow_three_mul_exp_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    (1 + x) ^ 3 * Real.exp (-(x ^ 2 / c)) ≤ 8 + 8 * c ^ 2 := by
  have he : x ^ 4 / (2 * c ^ 2) ≤ Real.exp (x ^ 2 / c) := by
    have h := Real.pow_div_factorial_le_exp (x := x ^ 2 / c) (by positivity) 2
    simp only [Nat.factorial] at h
    calc x ^ 4 / (2 * c ^ 2) = (x ^ 2 / c) ^ 2 / 2 := by field_simp
      _ ≤ _ := by simpa using h
  have h1 : 1 ≤ Real.exp (x ^ 2 / c) := Real.one_le_exp (by positivity)
  have hA : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
  have hB : 0 ≤ (x ^ 2 - 1) ^ 2 := sq_nonneg _
  have hC : 0 ≤ x * (x - 1) ^ 2 := mul_nonneg hx hA
  have hpoly : (1 + x) ^ 3 ≤ 8 + 4 * x ^ 4 := by nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h4 : 4 * x ^ 4 ≤ 8 * c ^ 2 * Real.exp (x ^ 2 / c) := by
    rw [div_le_iff₀ (by positivity)] at he; nlinarith
  have h8 : 8 ≤ 8 * Real.exp (x ^ 2 / c) := by linarith
  nlinarith

/-- The integrand of the symmetrized remainder bound on collision pairs. -/
private def remainderBound (g : Vel 3 → ℝ) (p : P × P) : ℝ≥0∞ :=
  ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2 / ‖p.1.1 - p.1.2‖ ^ 2 *
    Real.exp (-(‖p.1.1 - p.1.2‖ ^ 2 / 1920)) * (Real.exp (-(‖p.1.2‖ ^ 2 / 240)) * g p.1.2 ^ 2))

/-- If `g` is measurable, then `remainderBound g` is measurable. -/
private theorem measurable_remainderBound {g : Vel 3 → ℝ} (hg : Measurable g) :
    Measurable (remainderBound g) := by
  unfold remainderBound; fun_prop

/-- The pointwise bound behind the integrated remainder, on a forward collision. -/
private theorem remainder_pointwise {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ (v w σ : Vel 3), ‖σ‖ = 1 → 0 ≤ ⟪v - w, σ⟫ →
      |evenMixedGaussianRemainder ((v, w), (postVel v w σ, postVelStar v w σ))| ≤
        A * ‖v - postVel v w σ‖ ^ 2 * Real.exp (-(‖postVel v w σ‖ ^ 2 + ‖w‖ ^ 2) / 80))
    (g : Vel 3 → ℝ) (x : Z) (hf : 0 ≤ ⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫) :
    ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) * ENNReal.ofReal (|evenMixedGaussianRemainder
        (collisionPair x)| * |g (postVel x.1.1 x.1.2 x.2) * g x.1.2|) ≤
      ENNReal.ofReal (4 * A * (8 + 8 * 480 ^ 2)) * (remainderBound g (collisionPair x) +
        remainderBound g ((collisionPair x).2.swap, (collisionPair x).1.swap)) := by
  obtain ⟨⟨v, w⟩, σ⟩ := x
  have hσ : ‖(σ : Vel 3)‖ = 1 := norm_eq_of_mem_sphere σ
  simp only at hf ⊢
  have hR := hA v w σ hσ hf
  change |evenMixedGaussianRemainder (collisionPair ((v, w), σ))| ≤ _ at hR
  have hrev1 : ‖postVelStar v w σ - w‖ = ‖v - postVel v w σ‖ := by
    rw [postVelStar_sub_self, norm_neg, norm_sub_rev]
  have hrev2 : ‖postVelStar v w σ - postVel v w σ‖ = ‖v - w‖ := by
    rw [norm_sub_rev]; exact norm_postVel_sub_postVelStar hσ
  have e2 : remainderBound g ((collisionPair ((v, w), σ)).2.swap,
      (collisionPair ((v, w), σ)).1.swap) = ENNReal.ofReal (‖v - postVel v w σ‖ ^ 2 /
        ‖v - w‖ ^ 2 * Real.exp (-(‖v - w‖ ^ 2 / 1920)) *
          (Real.exp (-(‖postVel v w σ‖ ^ 2 / 240)) * g (postVel v w σ) ^ 2)) := by
    simp only [remainderBound, collisionPair, Prod.fst_swap, Prod.snd_swap]
    rw [hrev1, hrev2]
  have e1 : remainderBound g (collisionPair ((v, w), σ)) = ENNReal.ofReal
      (‖v - postVel v w σ‖ ^ 2 / ‖v - w‖ ^ 2 * Real.exp (-(‖v - w‖ ^ 2 / 1920)) *
        (Real.exp (-(‖w‖ ^ 2 / 240)) * g w ^ 2)) := rfl
  have hA1 : 0 ≤ ‖v - postVel v w σ‖ ^ 2 / ‖v - w‖ ^ 2 * Real.exp (-(‖v - w‖ ^ 2 / 1920)) *
      (Real.exp (-(‖w‖ ^ 2 / 240)) * g w ^ 2) := by positivity
  have hA2 : 0 ≤ ‖v - postVel v w σ‖ ^ 2 / ‖v - w‖ ^ 2 * Real.exp (-(‖v - w‖ ^ 2 / 1920)) *
      (Real.exp (-(‖postVel v w σ‖ ^ 2 / 240)) * g (postVel v w σ) ^ 2) := by positivity
  rw [e1, e2, ← ENNReal.ofReal_add hA1 hA2,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * A * (8 + 8 * 480 ^ 2))]
  refine ENNReal.ofReal_le_ofReal ?_
  clear e1 e2 hA1 hA2 hrev1 hrev2 hA
  set v' := postVel v w σ
  set u := ‖v - w‖
  set a := ‖v'‖
  set b := ‖w‖
  rcases eq_or_ne u 0 with hu | hu
  · have hvw : v = w := sub_eq_zero.1 (norm_eq_zero.1 hu)
    have hv' : v' = v := by simp only [v', postVel, hvw, sub_self, norm_zero, zero_div,
      zero_smul, add_zero]; module
    have : |evenMixedGaussianRemainder (collisionPair ((v, w), σ))| = 0 := by
      refine le_antisymm (hR.trans (le_of_eq ?_)) (abs_nonneg _)
      simp [hv']
    rw [this, zero_mul, mul_zero]
    positivity
  have hu0 : 0 < u := (norm_nonneg _).lt_of_ne' hu
  -- geometry
  have hdist : ‖v - v'‖ ^ 2 = u ^ 2 * (‖v - v'‖ ^ 2 / u ^ 2) := by field_simp
  have hab : u ≤ 2 * (a + b) := by
    have hh := half_norm_le_norm_postVel_zero (u := v - w) hσ hf
    rw [← postVel_sub] at hh
    have := norm_sub_le v' w
    linarith
  set t := ‖v - v'‖ ^ 2 / u ^ 2
  have ht0 : 0 ≤ t := by positivity
  set E := Real.exp (-((a ^ 2 + b ^ 2) / 240))
  have hE3 : Real.exp (-(a ^ 2 + b ^ 2) / 80) = E ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hx2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have hEx : E ≤ Real.exp (-((a + b) ^ 2 / 480)) := Real.exp_le_exp.2 (by linarith)
  have hEu : E ≤ Real.exp (-(‖v - w‖ ^ 2 / 1920)) := Real.exp_le_exp.2 (by nlinarith)
  have hM := one_add_pow_three_mul_exp_le (c := 480) (by norm_num)
    (add_nonneg (norm_nonneg v') (norm_nonneg w))
  -- `u^{2+γ} ≤ 8 (1 + a + b)³`
  have hγu : u ^ γ ≤ 1 + u := by
    rcases le_total u 1 with h1 | h1
    · linarith [Real.rpow_le_one hu0.le h1 hγ]
    · linarith [Real.rpow_le_self_of_one_le h1 hγ']
  have hpow : u ^ γ * u ^ 2 ≤ 8 * (1 + (a + b)) ^ 3 := by
    have h1 : u ^ γ * u ^ 2 ≤ (1 + u) ^ 3 := by
      nlinarith [Real.rpow_nonneg hu0.le γ, sq_nonneg u]
    have h2 : (1 + u) ^ 3 ≤ (1 + 2 * (a + b)) ^ 3 := by gcongr
    have h3 : (1 + 2 * (a + b)) ^ 3 ≤ 8 * (1 + (a + b)) ^ 3 := by
      have : 1 + 2 * (a + b) ≤ 2 * (1 + (a + b)) := by linarith
      calc (1 + 2 * (a + b)) ^ 3 ≤ (2 * (1 + (a + b))) ^ 3 := by gcongr
        _ = _ := by ring
    linarith
  -- AM-GM with the Gaussian weights
  have hgg : E * |g v' * g w| ≤ (Real.exp (-(a ^ 2 / 240)) * g v' ^ 2 +
      Real.exp (-(b ^ 2 / 240)) * g w ^ 2) / 2 := by
    have hEsplit : E = Real.exp (-(a ^ 2 / 480)) ^ 2 * Real.exp (-(b ^ 2 / 480)) ^ 2 := by
      rw [show E = Real.exp (-((a ^ 2 + b ^ 2) / 240)) from rfl, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; norm_num; ring
    have hea : Real.exp (-(a ^ 2 / 240)) = Real.exp (-(a ^ 2 / 480)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    have heb : Real.exp (-(b ^ 2 / 240)) = Real.exp (-(b ^ 2 / 480)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    set X := Real.exp (-(a ^ 2 / 480)) * |g v'|
    set Y := Real.exp (-(b ^ 2 / 480)) * |g w|
    have hXY : E * |g v' * g w| ≤ X * Y := by
      rw [hEsplit, abs_mul]
      have hx1 : Real.exp (-(a ^ 2 / 480)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := sq_nonneg a; linarith [div_nonneg this (by norm_num : (0 : ℝ) ≤ 480)])
      have hy1 : Real.exp (-(b ^ 2 / 480)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := sq_nonneg b; linarith [div_nonneg this (by norm_num : (0 : ℝ) ≤ 480)])
      have hx0 := (Real.exp_pos (-(a ^ 2 / 480))).le
      have hy0 := (Real.exp_pos (-(b ^ 2 / 480))).le
      simp only [X, Y]
      have hp : 0 ≤ |g v'| * |g w| := by positivity
      calc Real.exp (-(a ^ 2 / 480)) ^ 2 * Real.exp (-(b ^ 2 / 480)) ^ 2 * (|g v'| * |g w|)
          = (Real.exp (-(a ^ 2 / 480)) * Real.exp (-(b ^ 2 / 480))) *
            (Real.exp (-(a ^ 2 / 480)) * |g v'| * (Real.exp (-(b ^ 2 / 480)) * |g w|)) := by
            ring
        _ ≤ 1 * (Real.exp (-(a ^ 2 / 480)) * |g v'| * (Real.exp (-(b ^ 2 / 480)) * |g w|)) :=
            mul_le_mul_of_nonneg_right (mul_le_one₀ hx1 hy0 hy1)
              (mul_nonneg (mul_nonneg hx0 (abs_nonneg _)) (mul_nonneg hy0 (abs_nonneg _)))
        _ = _ := one_mul _
    calc E * |g v' * g w| ≤ X * Y := hXY
      _ ≤ (X ^ 2 + Y ^ 2) / 2 := by linarith [two_mul_le_add_sq X Y]
      _ = _ := by simp only [X, Y, hea, heb, mul_pow, sq_abs]
  -- the real inequality
  set eu := Real.exp (-(‖v - w‖ ^ 2 / 1920))
  set ea := Real.exp (-(a ^ 2 / 240))
  set eb := Real.exp (-(b ^ 2 / 240))
  set M₀ : ℝ := 8 + 8 * 480 ^ 2
  have hcore : u ^ γ * u ^ 2 * E ≤ 8 * M₀ := by
    calc u ^ γ * u ^ 2 * E ≤ 8 * (1 + (a + b)) ^ 3 * Real.exp (-((a + b) ^ 2 / 480)) := by
          gcongr
      _ ≤ 8 * M₀ := by rw [mul_assoc]; gcongr
  have hreal : u ^ γ * (|evenMixedGaussianRemainder (collisionPair ((v, w), σ))| *
      |g v' * g w|) ≤ 4 * A * M₀ * (t * eu * (eb * g w ^ 2) + t * eu * (ea * g v' ^ 2)) := by
    have hR' : |evenMixedGaussianRemainder (collisionPair ((v, w), σ))| ≤ A * (u ^ 2 * t) * E ^ 3
      := by rw [← hdist, ← hE3]; exact hR
    have hgu : 0 ≤ u ^ γ := Real.rpow_nonneg hu0.le _
    have hgg0 : 0 ≤ |g v' * g w| := abs_nonneg _
    have hAt : 0 ≤ A * t := mul_nonneg hA0 ht0
    have hcore0 : 0 ≤ u ^ γ * u ^ 2 * E := mul_nonneg (mul_nonneg hgu (sq_nonneg _)) hE0
    have heu0 : 0 ≤ eu := (Real.exp_pos _).le
    have hEg0 : 0 ≤ E * |g v' * g w| := mul_nonneg hE0 hgg0
    have h1 : u ^ γ * (|evenMixedGaussianRemainder (collisionPair ((v, w), σ))| *
        |g v' * g w|) ≤ u ^ γ * (A * (u ^ 2 * t) * E ^ 3 * |g v' * g w|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR' hgg0) hgu
    have h2 : u ^ γ * (A * (u ^ 2 * t) * E ^ 3 * |g v' * g w|) =
        A * t * (u ^ γ * u ^ 2 * E) * E * (E * |g v' * g w|) := by ring
    have h3 : A * t * (u ^ γ * u ^ 2 * E) * E * (E * |g v' * g w|) ≤
        A * t * (8 * M₀) * eu * ((ea * g v' ^ 2 + eb * g w ^ 2) / 2) := by
      have k1 : A * t * (u ^ γ * u ^ 2 * E) ≤ A * t * (8 * M₀) :=
        mul_le_mul_of_nonneg_left hcore hAt
      have k2 : A * t * (u ^ γ * u ^ 2 * E) * E ≤ A * t * (8 * M₀) * eu :=
        mul_le_mul k1 hEu hE0 (mul_nonneg hAt (by positivity))
      exact mul_le_mul k2 hgg hEg0 (mul_nonneg (mul_nonneg hAt (by positivity)) heu0)
    have h4 : A * t * (8 * M₀) * eu * ((ea * g v' ^ 2 + eb * g w ^ 2) / 2) =
        4 * A * M₀ * (t * eu * (eb * g w ^ 2) + t * eu * (ea * g v' ^ 2)) := by ring
    linarith
  exact hreal

/-- The Gaussian `∫ e^{-|u|²/1920} du`. -/
private theorem lintegral_exp_neg_ne_top :
    ∫⁻ u : Vel 3, ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2 / 1920))) ≠ ⊤ := by
  have hi := integrable_exp_neg_mul_norm_sq (b := 1 / 1920) (by norm_num)
  rw [← lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hi
  convert hi using 3; ring_nf

/-- **The integrated even remainder** at a cutoff `η`: `∫ |R| |g′ g⋆| dµ_{Φ b₂^η} ≤
E₁ ‖θ² b₂‖ ∫ e^{-|v|²/240} g²`, with `E₁` independent of `ε`, `η`. -/
theorem exists_lintegral_evenRemainder_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ E₁ : ℝ≥0∞, E₁ ≠ ⊤ ∧ ∀ {K J : CollisionKernel 3} {ε η : ℝ}, Measurable K.ang →
      (∀ r ≥ 0, J.kin r = r ^ γ) → J.ang = (grazingKernel K ε).ang → Measurable J.kin →
      ε ≤ Real.pi / 2 → ∀ {g : Vel 3 → ℝ}, Measurable g →
      ∫⁻ x, ENNReal.ofReal (|evenMixedGaussianRemainder (collisionPair x)| *
          |g (postVel x.1.1 x.1.2 x.2) * g x.1.2|) ∂(J.angularTruncation η).collisionMeasure ≤
        E₁ * grazingMoment K ε * ∫⁻ v, ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2 / 240)) * g v ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_evenMixedGaussianRemainder_le
  refine ⟨ENNReal.ofReal (4 * A * (8 + 8 * 480 ^ 2)) * 2 *
    (ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) *
      ∫⁻ u : Vel 3, ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2 / 1920)))),
    by have := lintegral_exp_neg_ne_top; finiteness,
    fun {K J ε η} hb0 hJk hJa hJkm hεπ {g} hg => ?_⟩
  set K₀ := maxwellGrazingKernel K ε
  set c : ℝ := 4 * A * (8 + 8 * 480 ^ 2)
  have hb₂ : Measurable (grazingKernel K ε).ang := measurable_grazingKernel_ang ε hb0
  have hK₀ηb : Measurable (K₀.angularTruncation η).ang :=
    K₀.measurable_angularTruncation_ang hb₂ η
  have hJηb : Measurable (J.angularTruncation η).ang :=
    J.measurable_angularTruncation_ang (hJa ▸ hb₂) η
  have hang : (K₀.angularTruncation η).ang = (J.angularTruncation η).ang := by
    simp only [CollisionKernel.angularTruncation, K₀, maxwellGrazingKernel, hJa]
  have hμm : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  set F : Z → ℝ≥0∞ := fun x => ENNReal.ofReal (|evenMixedGaussianRemainder (collisionPair x)| *
    |g (postVel x.1.1 x.1.2 x.2) * g x.1.2|)
  have hEm : Measurable (evenMixedGaussianRemainder (d := 3)) := by
    unfold evenMixedGaussianRemainder; simp_rw [stdMaxwellian_def]; fun_prop
  have hFm : Measurable F := by
    have hp := (continuous_collisionPair (d := 3)).measurable
    exact ((continuous_abs.measurable.comp (hEm.comp hp)).mul (by fun_prop)).ennreal_ofReal
  -- move the kinetic factor into the integrand
  have hkin : ∫⁻ x, F x ∂(J.angularTruncation η).collisionMeasure =
      ∫⁻ x, ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) * F x ∂(K₀.angularTruncation η).collisionMeasure :=
    lintegral_collisionMeasure_eq_of_kinetic_mul (K := J.angularTruncation η)
      (J := K₀.angularTruncation η) hJkm measurable_const hJηb hang
      (ρ := fun r => r ^ γ) (by fun_prop) (fun r hr => by
        change J.kin r = 1 * r ^ γ; rw [hJk r hr, one_mul]) hFm
  rw [hkin]
  -- the pointwise bound and the reverse symmetry
  have hfwd : IsForwardSupported (K₀.angularTruncation η) :=
    (isForwardSupported_maxwellGrazingKernel K hεπ).angularTruncation η
  have hrB := measurable_remainderBound hg
  have hp := (continuous_collisionPair (d := 3)).measurable
  have hrev : Measurable fun x : Z =>
      remainderBound g ((collisionPair x).2.swap, (collisionPair x).1.swap) :=
    hrB.comp (by fun_prop)
  have hstep1 : ∫⁻ x, ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) * F x
      ∂(K₀.angularTruncation η).collisionMeasure ≤
      ENNReal.ofReal c * (2 * ∫⁻ x, remainderBound g (collisionPair x)
        ∂(K₀.angularTruncation η).collisionMeasure) := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal c * (remainderBound g (collisionPair x) +
          remainderBound g ((collisionPair x).2.swap, (collisionPair x).1.swap))
            ∂(K₀.angularTruncation η).collisionMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [collisionMeasure_ae_forward' _ measurable_const hK₀ηb hfwd] with x hx
          exact remainder_pointwise hγ hγ' hA0 hA g x hx
      _ = _ := by
          have hsum : Measurable fun x : Z => remainderBound g (collisionPair x) +
              remainderBound g ((collisionPair x).2.swap, (collisionPair x).1.swap) :=
            (hrB.comp hp).add hrev
          have h1 : Measurable fun x : Z => remainderBound g (collisionPair x) := hrB.comp hp
          rw [lintegral_const_mul _ hsum, lintegral_add_left h1,
            lintegral_collisionPair_reverse_eq _ measurable_const hK₀ηb hrB, two_mul]
  refine hstep1.trans ?_
  set Ce := ∫⁻ u : Vel 3, ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2 / 1920)))
  set M₂ := grazingMoment K ε
  have hslice := lintegral_truncatedGrazing_eq hb0 (J := K₀) (γ := 0) (ε := ε) (η := η)
    (fun r _ => by simp [K₀, maxwellGrazingKernel]) rfl
    (H := fun x => remainderBound g (collisionPair x)) (hrB.comp hp)
  have hinner (vs : Vel 3) : ∫⁻ w : Vel 3 × S, ENNReal.ofReal (grazingWeight K 0 ε η vs w) *
      ENNReal.ofReal (‖w.1 - postVel w.1 vs w.2‖ ^ 2 / ‖w.1 - vs‖ ^ 2 *
        Real.exp (-(‖w.1 - vs‖ ^ 2 / 1920))) ∂(volume.prod (sphereMeasure 3)) ≤
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * M₂ * Ce := by
    have hgw := measurable_grazingWeight hb0 0 ε η vs
    have hm : Measurable fun w : Vel 3 × S => ENNReal.ofReal (grazingWeight K 0 ε η vs w) *
        ENNReal.ofReal (‖w.1 - postVel w.1 vs w.2‖ ^ 2 / ‖w.1 - vs‖ ^ 2 *
          Real.exp (-(‖w.1 - vs‖ ^ 2 / 1920))) := hgw.ennreal_ofReal.mul (by fun_prop)
    rw [lintegral_prod _ hm.aemeasurable]
    have hpt : ∀ᵐ v : Vel 3 ∂volume, ∫⁻ σ : S, ENNReal.ofReal (grazingWeight K 0 ε η vs (v, σ)) *
        ENNReal.ofReal (‖v - postVel v vs σ‖ ^ 2 / ‖v - vs‖ ^ 2 *
          Real.exp (-(‖v - vs‖ ^ 2 / 1920))) ∂sphereMeasure 3 ≤
        ENNReal.ofReal (Real.exp (-(‖v - vs‖ ^ 2 / 1920))) *
          (ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * M₂) := by
      filter_upwards [Measure.ae_ne volume vs] with v hv
      have hu : v - vs ≠ 0 := sub_ne_zero.2 hv
      have hu0 : 0 < ‖v - vs‖ := norm_pos_iff.2 hu
      have he : ‖‖v - vs‖⁻¹ • (v - vs)‖ = 1 := norm_smul_inv_norm hu
      have hsph := lintegral_sphere_grazing_le (ε := ε) hb0 he
      have hpt' (σ : S) : ENNReal.ofReal (grazingWeight K 0 ε η vs (v, σ)) *
          ENNReal.ofReal (‖v - postVel v vs σ‖ ^ 2 / ‖v - vs‖ ^ 2 *
            Real.exp (-(‖v - vs‖ ^ 2 / 1920))) ≤
          ENNReal.ofReal (Real.exp (-(‖v - vs‖ ^ 2 / 1920))) *
            (ENNReal.ofReal ((grazingKernel K ε).ang ⟪‖v - vs‖⁻¹ • (v - vs), (σ : Vel 3)⟫) *
              ENNReal.ofReal ((1 - ⟪‖v - vs‖⁻¹ • (v - vs), (σ : Vel 3)⟫) / 2)) := by
        have hσ : ‖(σ : Vel 3)‖ = 1 := norm_eq_of_mem_sphere σ
        have ht : ‖v - postVel v vs σ‖ ^ 2 / ‖v - vs‖ ^ 2 =
            (1 - ⟪‖v - vs‖⁻¹ • (v - vs), (σ : Vel 3)⟫) / 2 := by
          rw [norm_sub_rev, norm_postVel_sub_self_sq v vs hσ, real_inner_smul_left]
          field_simp
        have hgw' : grazingWeight K 0 ε η vs (v, σ) ≤
            (grazingKernel K ε).ang ⟪‖v - vs‖⁻¹ • (v - vs), (σ : Vel 3)⟫ := by
          simp only [grazingWeight, Real.rpow_zero, one_mul, ← inner_div_norm_eq_inner_inv_smul]
          exact (maxwellGrazingKernel K ε).angularTruncation_ang_le η _
        have hc0 : 0 ≤ (1 - ⟪‖v - vs‖⁻¹ • (v - vs), (σ : Vel 3)⟫) / 2 := by
          have := one_sub_inner_div_norm_nonneg (v - vs) hσ
          rw [inner_div_norm_eq_inner_inv_smul] at this; linarith
        rw [ht, ENNReal.ofReal_mul hc0]
        calc ENNReal.ofReal (grazingWeight K 0 ε η vs (v, σ)) *
              (ENNReal.ofReal ((1 - ⟪‖v - vs‖⁻¹ • (v - vs), (σ : Vel 3)⟫) / 2) *
                ENNReal.ofReal (Real.exp (-(‖v - vs‖ ^ 2 / 1920))))
            ≤ ENNReal.ofReal ((grazingKernel K ε).ang ⟪‖v - vs‖⁻¹ • (v - vs), (σ : Vel 3)⟫) *
              (ENNReal.ofReal ((1 - ⟪‖v - vs‖⁻¹ • (v - vs), (σ : Vel 3)⟫) / 2) *
                ENNReal.ofReal (Real.exp (-(‖v - vs‖ ^ 2 / 1920)))) := by
              gcongr
          _ = _ := by ring
      refine (lintegral_mono hpt').trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hsph _
    refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
    have htr := lintegral_sub_right_eq_self (μ := (volume : Measure (Vel 3)))
      (fun u : Vel 3 => ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2 / 1920)))) vs
    rw [lintegral_mul_const _ (by fun_prop), htr]
    ring
  calc ENNReal.ofReal c * (2 * ∫⁻ x, remainderBound g (collisionPair x)
        ∂(K₀.angularTruncation η).collisionMeasure)
      = ENNReal.ofReal c * (2 * ∫⁻ vs, ENNReal.ofReal (Real.exp (-(‖vs‖ ^ 2 / 240)) * g vs ^ 2) *
          ∫⁻ w : Vel 3 × S, ENNReal.ofReal (grazingWeight K 0 ε η vs w) *
            ENNReal.ofReal (‖w.1 - postVel w.1 vs w.2‖ ^ 2 / ‖w.1 - vs‖ ^ 2 *
              Real.exp (-(‖w.1 - vs‖ ^ 2 / 1920))) ∂(volume.prod (sphereMeasure 3))) := by
        rw [hslice]
        congr 2
        refine lintegral_congr fun vs => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w => ?_
        simp only [remainderBound, collisionPair]
        have h0 := grazingWeight_nonneg K 0 ε η vs w
        have h2 : 0 ≤ Real.exp (-(‖vs‖ ^ 2 / 240)) * g vs ^ 2 :=
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h2]
        congr 1; ring
    _ ≤ ENNReal.ofReal c * (2 * ∫⁻ vs, ENNReal.ofReal (Real.exp (-(‖vs‖ ^ 2 / 240)) * g vs ^ 2) *
          (ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * M₂ * Ce)) := by
        gcongr with vs
        exact hinner vs
    _ = _ := by
        rw [lintegral_mul_const _ ((by fun_prop : Measurable fun vs : Vel 3 =>
          Real.exp (-(‖vs‖ ^ 2 / 240)) * g vs ^ 2).ennreal_ofReal)]
        ring

/-! ### The cancellation-kernel pairing -/

/-- **The `I₂` term of Lemma 2.15**: the pairing with the truncated cancellation kernel of `b₂` is
at most `16 |S¹| ‖θ² b₂‖ (∫ µ ⟨v⟩^γ) ∫ ⟨v⟩^γ g²`. -/
theorem ofReal_cancellationPairing_le {K : CollisionKernel 3} (hb0 : Measurable K.ang)
    {γ ε η : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hη : 0 ≤ η) (hfin : grazingMoment K ε ≠ ⊤)
    {g : Vel 3 → ℝ} (hg : Measurable g) :
    ENNReal.ofReal (∫ w, (q w * g w) * ∫ v, (q v * g v) *
        cancellationKernel 3 (fun u t => u ^ γ * (grazingKernel K ε).ang t) η ‖v - w‖) ≤
      ENNReal.ofReal (16 * UnitSphereArea.unitSphereArea (3 - 1)) * grazingMoment K ε *
        (∫⁻ v, ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ)) *
          weightedVelocityEnergy γ g := by
  set Sk := fun r : ℝ => cancellationKernel 3 (fun u t => u ^ γ * (grazingKernel K ε).ang t) η r
  set c : ℝ := UnitSphereArea.unitSphereArea (3 - 1) * (8 * (grazingMoment K ε).toReal)
  have hc : 0 ≤ c := mul_nonneg (UnitSphereArea.unitSphereArea_nonneg _)
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  have hS0 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ Sk r := cancellationKernel_grazing_nonneg hγ hγ' hη hr
  have hS (v w : Vel 3) : Sk ‖v - w‖ ≤ 2 * c * (bracket v ^ γ * bracket w ^ γ) := by
    have h1 := cancellationKernel_grazing_le hb0 hγ hγ' hη (norm_nonneg (v - w)) hfin (ε := ε)
    have hn : ‖v - w‖ ≤ 2 * bracket v * bracket w := by
      have := norm_sub_le v w
      nlinarith [norm_le_bracket v, norm_le_bracket w, one_le_bracket v, one_le_bracket w]
    have h2 : ‖v - w‖ ^ γ ≤ 2 * (bracket v ^ γ * bracket w ^ γ) := by
      calc ‖v - w‖ ^ γ ≤ (2 * bracket v * bracket w) ^ γ :=
            Real.rpow_le_rpow (norm_nonneg _) hn hγ
        _ = 2 ^ γ * (bracket v ^ γ * bracket w ^ γ) := by
            rw [Real.mul_rpow (mul_nonneg (by norm_num) (bracket_pos _).le) (bracket_pos _).le,
              Real.mul_rpow (by norm_num) (bracket_pos _).le]; ring
        _ ≤ 2 * (bracket v ^ γ * bracket w ^ γ) := by
            have h2γ : (2 : ℝ) ^ γ ≤ 2 := by
              calc (2 : ℝ) ^ γ ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ'
                _ = 2 := Real.rpow_one 2
            exact mul_le_mul_of_nonneg_right h2γ
              (mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _))
    calc Sk ‖v - w‖ ≤ UnitSphereArea.unitSphereArea (3 - 1) *
          (8 * ‖v - w‖ ^ γ * (grazingMoment K ε).toReal) := h1
      _ = c * ‖v - w‖ ^ γ := by simp only [c]; ring
      _ ≤ c * (2 * (bracket v ^ γ * bracket w ^ γ)) := mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by ring
  set p : Vel 3 → ℝ := fun v => q v * g v
  have hpm : Measurable p := (continuous_maxwellian.sqrt.measurable).mul hg
  have hbr := (continuous_bracket_rpow (E := Vel 3) γ).measurable
  -- reduce to a double lower integral
  have hstep (w : Vel 3) : ENNReal.ofReal ‖p w * ∫ v, p v * Sk ‖v - w‖‖ ≤
      ∫⁻ v, ENNReal.ofReal (2 * c * (|p w| * bracket w ^ γ) * (|p v| * bracket v ^ γ)) := by
    rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
    have hint := norm_integral_le_lintegral_norm (μ := (volume : Measure (Vel 3)))
      (fun v => p v * Sk ‖v - w‖)
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hint |>.trans
      ENNReal.ofReal_toReal_le) _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (hS0 _ (norm_nonneg _))]
    have := hS v w
    have hpv := abs_nonneg (p v)
    have hpw := abs_nonneg (p w)
    calc |p w| * (|p v| * Sk ‖v - w‖) ≤ |p w| * (|p v| * (2 * c * (bracket v ^ γ * bracket w ^ γ)))
        := by gcongr
      _ = _ := by ring
  -- AM-GM and Tonelli
  set Cq := ∫⁻ v, ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ)
  set W := weightedVelocityEnergy γ g
  have hμm : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hamgm (v w : Vel 3) : ENNReal.ofReal (2 * c * (|p w| * bracket w ^ γ) *
      (|p v| * bracket v ^ γ)) ≤ ENNReal.ofReal c *
        (ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ) *
          ENNReal.ofReal (bracket w ^ γ * g w ^ 2) +
        ENNReal.ofReal (stdMaxwellian 3 w * bracket w ^ γ) *
          ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) := by
    have hμv := (stdMaxwellian_pos v).le
    have hμw := (stdMaxwellian_pos w).le
    have hbv := bracket_rpow_nonneg v γ
    have hbw := bracket_rpow_nonneg w γ
    rw [← ENNReal.ofReal_mul (mul_nonneg hμv hbv), ← ENNReal.ofReal_mul (mul_nonneg hμw hbw),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hqv : q v ^ 2 = stdMaxwellian 3 v := Real.sq_sqrt hμv
    have hqw : q w ^ 2 = stdMaxwellian 3 w := Real.sq_sqrt hμw
    have hpp : |p w| * |p v| ≤ (stdMaxwellian 3 v * g w ^ 2 + stdMaxwellian 3 w * g v ^ 2) / 2 := by
      have ha : (Real.sqrt (stdMaxwellian 3 v) * |g w|) ^ 2 = stdMaxwellian 3 v * g w ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hμv, sq_abs]
      have hb : (Real.sqrt (stdMaxwellian 3 w) * |g v|) ^ 2 = stdMaxwellian 3 w * g v ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hμw, sq_abs]
      have hab := two_mul_le_add_sq (Real.sqrt (stdMaxwellian 3 v) * |g w|)
        (Real.sqrt (stdMaxwellian 3 w) * |g v|)
      have hpw' : |p w| * |p v| = Real.sqrt (stdMaxwellian 3 v) * |g w| *
          (Real.sqrt (stdMaxwellian 3 w) * |g v|) := by
        simp only [p, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
      rw [hpw']; linarith
    have hB : 0 ≤ bracket v ^ γ * bracket w ^ γ := mul_nonneg hbv hbw
    calc 2 * c * (|p w| * bracket w ^ γ) * (|p v| * bracket v ^ γ)
        = 2 * c * (bracket v ^ γ * bracket w ^ γ) * (|p w| * |p v|) := by ring
      _ ≤ 2 * c * (bracket v ^ γ * bracket w ^ γ) *
          ((stdMaxwellian 3 v * g w ^ 2 + stdMaxwellian 3 w * g v ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hpp (by positivity)
      _ = _ := by ring
  have hF : ∀ w, ENNReal.ofReal ‖p w * ∫ v, p v * Sk ‖v - w‖‖ ≤
      ∫⁻ v, ENNReal.ofReal c * (ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ) *
          ENNReal.ofReal (bracket w ^ γ * g w ^ 2) +
        ENNReal.ofReal (stdMaxwellian 3 w * bracket w ^ γ) *
          ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) :=
    fun w => (hstep w).trans (lintegral_mono fun v => hamgm v w)
  have hval : ∫⁻ w, ∫⁻ v, ENNReal.ofReal c * (ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ) *
          ENNReal.ofReal (bracket w ^ γ * g w ^ 2) +
        ENNReal.ofReal (stdMaxwellian 3 w * bracket w ^ γ) *
          ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) = ENNReal.ofReal c * (2 * (Cq * W)) := by
    have hm1 : Measurable fun v : Vel 3 => ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ) :=
      (hμm.mul hbr).ennreal_ofReal
    have hm2 : Measurable fun v : Vel 3 => ENNReal.ofReal (bracket v ^ γ * g v ^ 2) :=
      (hbr.mul (hg.pow_const 2)).ennreal_ofReal
    have hinner (w : Vel 3) : ∫⁻ v, ENNReal.ofReal c *
        (ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ) *
          ENNReal.ofReal (bracket w ^ γ * g w ^ 2) +
        ENNReal.ofReal (stdMaxwellian 3 w * bracket w ^ γ) *
          ENNReal.ofReal (bracket v ^ γ * g v ^ 2)) = ENNReal.ofReal c *
        (Cq * ENNReal.ofReal (bracket w ^ γ * g w ^ 2) +
          ENNReal.ofReal (stdMaxwellian 3 w * bracket w ^ γ) * W) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (hm1.mul_const _), lintegral_mul_const _ hm1,
        lintegral_const_mul _ hm2]
      simp only [Cq, W, weightedVelocityEnergy]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm2.const_mul _),
      lintegral_const_mul _ hm2, lintegral_mul_const _ hm1]
    simp only [Cq, W, weightedVelocityEnergy]
    ring
  calc ENNReal.ofReal (∫ w, p w * ∫ v, p v * Sk ‖v - w‖)
      ≤ ENNReal.ofReal ‖∫ w, p w * ∫ v, p v * Sk ‖v - w‖‖ :=
        ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
    _ ≤ ∫⁻ w, ENNReal.ofReal ‖p w * ∫ v, p v * Sk ‖v - w‖‖ :=
        (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans
          ENNReal.ofReal_toReal_le
    _ ≤ ENNReal.ofReal c * (2 * (Cq * W)) := (lintegral_mono hF).trans_eq hval
    _ = _ := by
        have hS0 := UnitSphereArea.unitSphereArea_nonneg (3 - 1)
        have hc' : ENNReal.ofReal c = ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * 8) *
            grazingMoment K ε := by
          rw [show c = UnitSphereArea.unitSphereArea (3 - 1) * 8 * (grazingMoment K ε).toReal by
            simp only [c]; ring, ENNReal.ofReal_mul (mul_nonneg hS0 (by norm_num)),
            ENNReal.ofReal_toReal hfin]
        have h16 : ENNReal.ofReal (16 * UnitSphereArea.unitSphereArea (3 - 1)) =
            2 * ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * 8) := by
          rw [show (16 : ℝ) * UnitSphereArea.unitSphereArea (3 - 1) =
            2 * (UnitSphereArea.unitSphereArea (3 - 1) * 8) by ring,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rw [hc', h16]; ring

/-! ### AMSY (4.8) -/

/-- `∫⁻ v : Vel 3, ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ)` is finite. -/
private theorem lintegral_stdMaxwellian_mul_bracket_ne_top (γ : ℝ) :
    ∫⁻ v : Vel 3, ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ) ≠ ⊤ := by
  obtain ⟨Cm, hCm, hb⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le (E := Vel 3)
    0 γ 0 (by simp) (ρ := 1 / 2) (by norm_num)
  have hc : 0 ≤ (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) := by positivity
  have hpt (v : Vel 3) : ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2)) *
        ENNReal.ofReal (‖v‖ ^ (0 : ℝ) * bracket v ^ γ * bracket (v + 0) ^ (0 : ℝ) *
          Real.exp (-(1 / 2 * ‖v + 0‖ ^ 2))) := by
    rw [← ENNReal.ofReal_mul hc, stdMaxwellian_def]
    congr 1
    simp only [Real.rpow_zero, one_mul, mul_one, add_zero]
    rw [show -‖v‖ ^ 2 / 2 = -(1 / 2 * ‖v‖ ^ 2) by ring]
    push_cast; ring
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (by finiteness) (hb 0))

/-- **AMSY (4.8)** ([9, Lemma 2.15] for `Φ b₂`): for the grazing kernel `Φ b₂`, `Φ(r) = r^γ`,
`P(f) ≤ D(f) + E ‖θ² b₂‖ ∫ ⟨v⟩^γ f²`, with `P` the single-particle form (`½ ∫ B µ⋆ µ (F′ - F)²`,
the first term of (4.5)) and `D` the linearized Dirichlet form (`-⟨L_{Φ,b₂} f, f⟩`), and `E`
independent of `ε`. The paper's bound has the Gaussian weight `µ^{1/103}`; the weight `⟨v⟩^γ` here
is an upper bound for the one the proof produces (`e^{-|v|²/240}` and `µ⟨v⟩^γ`). -/
theorem exists_particleDirichletForm_grazing_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ E : ℝ≥0∞, E ≠ ⊤ ∧ ∀ {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0},
      HasAngularTailBound K s C → s < 1 → ∀ {J : CollisionKernel 3} {ε : ℝ},
      (∀ r ≥ 0, J.kin r = r ^ γ) → J.ang = (grazingKernel K ε).ang → Measurable J.kin →
      ε ≤ Real.pi / 2 → grazingMoment K ε ≠ ⊤ → ∀ {f : Vel 3 → ℝ}, Measurable f →
      weightedVelocityEnergy γ f ≠ ⊤ →
      particleDirichletForm J f ≤ linearizedDirichletForm J f +
        E * grazingMoment K ε * weightedVelocityEnergy γ f := by
  obtain ⟨E₁, hE₁, hrem⟩ := exists_lintegral_evenRemainder_le hγ hγ'
  set E₂ : ℝ≥0∞ := ENNReal.ofReal (16 * UnitSphereArea.unitSphereArea (3 - 1)) *
    ∫⁻ v, ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ)
  have hE₂ : E₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_stdMaxwellian_mul_bracket_ne_top γ)
  refine ⟨E₁ + E₂, by finiteness, fun {K s C} h hs {J ε} hJk hJa hJkm hεπ hfin {f} hf hW => ?_⟩
  have hb0 := h.measurable_ang
  have hb₂ : Measurable (grazingKernel K ε).ang := measurable_grazingKernel_ang ε hb0
  have hJb : Measurable J.ang := hJa ▸ hb₂
  have hJt : HasAngularTailBound J s C :=
    h.of_ang_le hJb (fun t => by rw [hJa]; exact grazingKernel_ang_le K ε t)
  have hJf : IsForwardSupported J := fun θ hθ => by
    rw [hJa]; exact isForwardSupported_maxwellGrazingKernel K hεπ θ hθ
  have hμm : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  set M₂ := grazingMoment K ε
  set W := weightedVelocityEnergy γ f
  have heW : ∫⁻ v, ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2 / 240)) * f v ^ 2) ≤ W := by
    refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-(‖v‖ ^ 2 / 240)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sq_nonneg ‖v‖; linarith [div_nonneg this (by norm_num : (0 : ℝ) ≤ 240)])
    have h2 : 1 ≤ bracket v ^ γ := Real.one_le_rpow (one_le_bracket v) hγ
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
  refine particleDirichletForm_le_of_angularTruncation_le J hJkm hJb hf fun η hη => ?_
  have hJηb := J.measurable_angularTruncation_ang hJb η
  obtain ⟨hL, hG, hPfin⟩ := hJt.integrable_mixed_gain_loss_angularTruncation (by norm_num)
    (by push_cast; linarith) hJkm hJk hη hf hW
  have hmass : (∫⁻ θ in Ioc η Real.pi, ENNReal.ofReal
      (Real.sin θ ^ (3 - 2) * J.ang (Real.cos θ))) ≠ ⊤ := by
    rcases le_or_gt η Real.pi with hηπ | hηπ
    · exact ne_top_of_le_ne_top (by finiteness) (hJt.lintegral_Ioc_le η ⟨hη, hηπ⟩)
    · rw [Ioc_eq_empty (not_lt.2 hηπ.le), Measure.restrict_empty, lintegral_zero_measure]
      exact ENNReal.zero_ne_top
  have hP := integrable_referenceMixedGain_angularTruncation (d := 3) (by norm_num)
    (by push_cast; linarith) hJkm (fun r hr => hJk r hr.le) hJb hJf hη hmass hf hW
  have hrem' := hrem (η := η) hb0 hJk hJa hJkm hεπ hf
  have hRm : Measurable fun x : Z => evenMixedGaussianRemainder (collisionPair x) *
      (f (postVel x.1.1 x.1.2 x.2) * f x.1.2) := by
    have hEm : Measurable (evenMixedGaussianRemainder (d := 3)) := by
      unfold evenMixedGaussianRemainder; simp_rw [stdMaxwellian_def]; fun_prop
    exact (hEm.comp (continuous_collisionPair (d := 3)).measurable).mul (by fun_prop)
  have hRfin : ∫⁻ x, ‖evenMixedGaussianRemainder (collisionPair x) *
      (f (postVel x.1.1 x.1.2 x.2) * f x.1.2)‖ₑ ∂(J.angularTruncation η).collisionMeasure ≤
        E₁ * M₂ * W := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hrem'.trans (by gcongr))
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
  have hR : Integrable (fun x : Z => evenMixedGaussianRemainder (collisionPair x) *
      (f (postVel x.1.1 x.1.2 x.2) * f x.1.2)) (J.angularTruncation η).collisionMeasure :=
    ⟨hRm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
      (hRfin.trans_lt (by finiteness))⟩
  have hid := symmetricPerturbationPairing_mixed_eq_even_add_cancellation (d := 3) (by norm_num)
    hJf hJb hη.le (φ := fun r => r ^ γ) (by fun_prop) hJkm hJk hf hL hG hP hR
  have hcanc := ofReal_cancellationPairing_le hb0 hγ hγ' hη.le hfin hf
  rw [← hJa] at hcanc
  have hE : ENNReal.ofReal (symmetricPerturbationPairing (J.angularTruncation η) f
      (fun v => Real.sqrt (stdMaxwellian 3 v)) f) ≤ (E₁ + E₂) * M₂ * W := by
    rw [hid]
    refine (ENNReal.ofReal_add_le).trans ?_
    have h1 : ENNReal.ofReal (∫ x, evenMixedGaussianRemainder (collisionPair x) *
        (f (postVel x.1.1 x.1.2 x.2) * f x.1.2) ∂(J.angularTruncation η).collisionMeasure) ≤
        E₁ * M₂ * W :=
      ((ENNReal.ofReal_le_ofReal (Real.le_norm_self _)).trans
        ((ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans
          ENNReal.ofReal_toReal_le)).trans (by simpa only [ofReal_norm] using hRfin)
    have h2 := hcanc.trans_eq (show (ENNReal.ofReal (16 * UnitSphereArea.unitSphereArea (3 - 1)) *
        grazingMoment K ε * ∫⁻ (v : Vel 3), ENNReal.ofReal (stdMaxwellian 3 v * bracket v ^ γ)) *
        weightedVelocityEnergy γ f = E₂ * M₂ * W by simp only [E₂, M₂, W]; ring)
    calc _ ≤ E₁ * M₂ * W + E₂ * M₂ * W := add_le_add h1 h2
      _ = _ := by ring
  have hD : linearizedDirichletForm (J.angularTruncation η) f ≤ linearizedDirichletForm J f := by
    unfold linearizedDirichletForm
    exact mul_le_mul_right (lintegral_mono' (collisionMeasure_angularTruncation_le J η) le_rfl) _
  exact (particleDirichletForm_le_linearizedDirichletForm_add_of_mixed_le
    (J.angularTruncation η) hJkm hJηb hf hPfin hE).trans (add_le_add hD le_rfl)

end KineticTheory.Boltzmann.AMSY

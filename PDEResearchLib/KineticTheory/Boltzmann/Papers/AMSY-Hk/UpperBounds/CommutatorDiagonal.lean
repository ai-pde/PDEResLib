import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.CommutatorDifference
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.SharpUpperBound
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.OrderEquivalence
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.LittlewoodPaley.Dyadic

/-! # The diagonal trilinear estimate for the damped kernel in AMSY (3.12) -/

open MeasureTheory PDEResLib FourierTransform Filter Metric
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ

/-- Multiplication of a complex Schwartz test by the bracket weight of exponent `p`. -/
private def commutatorBracket (p : ℝ) (f : S) : S :=
  SchwartzMap.smulLeftCLM ℂ (bracketWeight p) f

/-- `commutatorBracket p f v` equals `bracket v ^ p • f v`. -/
private theorem commutatorBracket_apply (p : ℝ) (f : S) (v : V) :
    commutatorBracket p f v = bracket v ^ p • f v :=
  smulLeftCLM_bracketWeight_apply p f v

/-- `commutatorBracket a (commutatorBracket b f)` equals `commutatorBracket (a + b) f`. -/
private theorem commutatorBracket_add (a b : ℝ) (f : S) :
    commutatorBracket a (commutatorBracket b f) = commutatorBracket (a + b) f := by
  ext v
  simp only [commutatorBracket_apply, smul_smul, ← Real.rpow_add (bracket_pos v)]

/-- The extended norm of `(WeightedBesselPotentialSpace.ofSchwartz (commutatorBracket b f) : H t a
2)` equals the extended norm of `(WeightedBesselPotentialSpace.ofSchwartz f : H t (a + b) 2)`. -/
private theorem enorm_commutatorBracket (t a b : ℝ) (f : S) :
    ‖(WeightedBesselPotentialSpace.ofSchwartz (commutatorBracket b f) : H t a 2)‖ₑ =
      ‖(WeightedBesselPotentialSpace.ofSchwartz f : H t (a + b) 2)‖ₑ := by
  rw [enorm_ofSchwartz, enorm_ofSchwartz]
  change eLpNorm _ _ _ = eLpNorm
    (fun ξ => bracket ξ ^ t • 𝓕 (commutatorBracket (a + b) f) ξ) _ _
  simp only [show SchwartzMap.smulLeftCLM ℂ (bracketWeight a) (commutatorBracket b f) =
    commutatorBracket (a + b) f from commutatorBracket_add a b f]

/-- Symmetric velocity weights in the application of the trilinear theorem in (3.12).
The first input retains the corrected weighted L² factor. The reduced Sobolev weight
can be negative. The estimate uses the paper's choice range with epsilon equal to one
minus the original angular order. -/
theorem exists_enorm_weakCollision_commutator_diagonal_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 1 / 2 ≤ s) (hs₁ : s < 1) (hγ : 0 ≤ γ) :
    let t := (3 * s - 1) / 2
    let w := γ / 2 + t - 1
    let J := commutatorKernel K γ (1 - s)
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f g : S, (∀ v, (f v).im = 0) → (∀ v, (g v).im = 0) →
      let G := commutatorBracket (-2) g
      ‖weakCollision J (fun v => bracket v * (f v).re) (fun v => (G v).re) G‖ₑ ≤
        B * (eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * (f v).re) 1 volume +
          eLpNorm (fun v => bracket v * (f v).re) 2 volume) *
          ‖(WeightedBesselPotentialSpace.ofSchwartz g : H t w 2)‖ₑ ^ 2 := by
  dsimp only
  let t := (3 * s - 1) / 2
  let a := (2 + γ) / 2 + t
  obtain ⟨C', hJ, hfwdJ, ht₀, hts, hkin⟩ :=
    exists_commutatorKernel_parameters (γ := γ) hK hfwd hs₀ hs₁
  change 0 < t at ht₀
  change t < s at hts
  change HasAngularTailBound _ t _ at hJ
  have ht₁ : t < 1 := hts.trans hs₁
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hβ : 0 < 2 + γ + 2 * t := by linarith
  obtain ⟨B, hB, hQ⟩ := hJ.exists_enorm_weakCollision_power_weighted_le
    hfwdJ ht₀ ht₁ (by linarith : -1 < 2 + γ + 2 * t)
    ht₀.le ht₀.le (by ring) hkin (w₁ := a) (w₂ := a) zero_lt_one (by dsimp [a]; ring)
  refine ⟨B, hB, fun f g hf hg => ?_⟩
  let F := commutatorBracket 1 f
  let G := commutatorBracket (-2) g
  have hF (v : V) : (F v).im = 0 := by simp [F, commutatorBracket_apply, hf]
  have hG (v : V) : (G v).im = 0 := by
    change (commutatorBracket (-2) g v).im = 0
    rw [commutatorBracket_apply, Complex.smul_im, hg, smul_zero]
  have heF (v : V) : (F v).re = bracket v * (f v).re := by
    simp [F, commutatorBracket_apply]
  have hu : max (2 + γ + 2 * t + max (-a) 0 + max (-a) 0) 0 = 2 + γ + 2 * t := by
    simp [max_eq_right (neg_nonpos.mpr ha), max_eq_left hβ.le]
  have hQ' := hQ F G G hF hG hG
  simp only [if_pos hβ, hu, max_eq_right (neg_nonpos.mpr hβ.le), Real.rpow_zero, one_mul,
    heF, G, enorm_commutatorBracket] at hQ'
  have hw : a + (-2) = γ / 2 + t - 1 := by dsimp [a]; ring
  rw [hw, ← pow_two] at hQ'
  refine hQ'.trans ?_
  gcongr
  apply eLpNorm_mono
  intro v
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _),
    ← mul_assoc, ← Real.rpow_add_one (bracket_pos v).ne']
  exact mul_le_mul_of_nonneg_right (bracket_rpow_mono (by linarith)) (abs_nonneg _)

/-- If `G` is differentiable, then `weakCollision K F G (fun v => (G v : ℂ))` equals
`((weakCollision K F G G : ℝ) : ℂ)`. -/
private theorem weakCollision_ofReal_test (K : CollisionKernel 3) (F G : V → ℝ)
    (hG : Differentiable ℝ G) :
    weakCollision K F G (fun v => (G v : ℂ)) = ((weakCollision K F G G : ℝ) : ℂ) := by
  have hd (v : V) : fderiv ℝ (fun w => (G w : ℂ)) v =
      Complex.ofRealCLM.comp (fderiv ℝ G v) :=
    (Complex.ofRealCLM.hasFDerivAt.comp v (hG v).hasFDerivAt).fderiv
  unfold weakCollision angularRemainder
  simp_rw [hd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have he (v w : V) (σ : Metric.sphere (0 : V) 1) :
      (if ‖postVel v w σ - v‖ ≤ 1 then ((fderiv ℝ G v (postVel v w σ - v) : ℝ) : ℂ) else 0) =
        ((if ‖postVel v w σ - v‖ ≤ 1 then fderiv ℝ G v (postVel v w σ - v) else 0 : ℝ) : ℂ) := by
    split_ifs <;> simp
  simp_rw [he, ← Complex.ofReal_sub, Complex.real_smul, ← Complex.ofReal_mul,
    integral_complex_ofReal, ← Complex.ofReal_add, smul_eq_mul]
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]

/-- If `0 ≤ t`, then `(∫⁻ v, ENNReal.ofReal (bracket v ^ (2 + γ) * (commutatorBracket (-2) g v).re
^ 2))` is bounded above by `‖(WeightedBesselPotentialSpace.ofSchwartz g : H t (γ / 2 + t - 1) 2)‖ₑ
^ 2`. -/
private theorem lintegral_sq_commutatorBracket_le {γ t : ℝ} (ht : 0 ≤ t) (g : S) :
    (∫⁻ v, ENNReal.ofReal (bracket v ^ (2 + γ) * (commutatorBracket (-2) g v).re ^ 2)) ≤
      ‖(WeightedBesselPotentialSpace.ofSchwartz g : H t (γ / 2 + t - 1) 2)‖ₑ ^ 2 := by
  let a := γ / 2 - 1
  let u := commutatorBracket a g
  let w := commutatorBracket (γ / 2 + t - 1) g
  have hpoint (v : V) : ENNReal.ofReal (bracket v ^ (2 + γ) * (commutatorBracket (-2) g v).re ^ 2) ≤
      ‖u v‖ₑ ^ 2 := by
    have hp : bracket v ^ (2 + γ) * (bracket v ^ (-2 : ℝ) * (g v).re) ^ 2 =
        (bracket v ^ a * (g v).re) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_assoc, ← Real.rpow_natCast (bracket v ^ (-2 : ℝ)) 2,
        ← Real.rpow_natCast (bracket v ^ a) 2, ← Real.rpow_mul (bracket_pos v).le,
        ← Real.rpow_mul (bracket_pos v).le, ← Real.rpow_add (bracket_pos v)]
      congr 2
      dsimp [a]
      ring
    simp only [commutatorBracket_apply, Complex.smul_re, smul_eq_mul, hp, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs (bracket v ^ a * (g v).re)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    dsimp only [u]
    rw [abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _), commutatorBracket_apply, norm_smul,
      Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (bracket_rpow_nonneg _ _)
  refine (lintegral_mono hpoint).trans ?_
  rw [← eLpNorm_two_sq]
  apply pow_le_pow_left₀ zero_le
  calc
    _ ≤ eLpNorm w 2 volume := by
      apply eLpNorm_mono
      intro v
      simp only [u, w, commutatorBracket_apply, norm_smul,
        Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (bracket_rpow_mono (by dsimp [a]; linarith)) (norm_nonneg _)
    _ = ‖(BesselPotentialSpace.ofSchwartz w : BesselPotentialSpace V ℂ 0 2)‖ₑ :=
      (BesselPotentialSpace.enorm_ofSchwartz_zero w).symm
    _ ≤ _ := by
      rw [enorm_besselPotentialSpace_ofSchwartz, enorm_ofSchwartz]
      apply eLpNorm_mono
      intro ξ
      change ‖bracket ξ ^ (0 : ℝ) • 𝓕 w ξ‖ ≤ ‖bracket ξ ^ t • 𝓕 w ξ‖
      rw [Real.rpow_zero, one_smul, norm_smul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (one_le_bracket _) ht)

/-- The squared difference in (3.10), after the angular cutoff is removed,
on the real Schwartz core with a nonnegative first input. The weight loss
from the factor (G = ⟨v⟩⁻² g) is included in the output norm. -/
theorem exists_collisionDifferenceEnergyWith_commutator_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) :
    let t := (3 * s - 1) / 2
    let J := commutatorKernel K γ (1 - s)
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f g : S, (∀ v, (f v).im = 0) → (∀ v, (g v).im = 0) →
      (∀ v, 0 ≤ (f v).re) →
      collisionDifferenceEnergyWith J (fun v => bracket v * (f v).re)
        (fun v => (commutatorBracket (-2) g v).re) ≤
        A * (eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * (f v).re) 1 volume +
          eLpNorm (fun v => bracket v * (f v).re) 2 volume) *
          ‖(WeightedBesselPotentialSpace.ofSchwartz g : H t (γ / 2 + t - 1) 2)‖ₑ ^ 2 := by
  intro t J
  obtain ⟨B, hB, hb⟩ := exists_enorm_weakCollision_commutator_diagonal_le hK hfwd hs₀ hs hγ
  obtain ⟨D, hD, hd⟩ := exists_commutator_difference_le_cancellation_add_weak hK hfwd hs₀ hs hγ
  refine ⟨D + 2 * B, by finiteness, fun f g hf hg hf₀ => ?_⟩
  let F := (commutatorBracket 1 f).postcompCLM Complex.reCLM
  let G := (commutatorBracket (-2) g).postcompCLM Complex.reCLM
  let U := eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * (f v).re) 1 volume
  let V₂ := eLpNorm (fun v => bracket v * (f v).re) 2 volume
  let M := ‖(WeightedBesselPotentialSpace.ofSchwartz g : H t (γ / 2 + t - 1) 2)‖ₑ ^ 2
  have hF (v : V) : F v = bracket v * (f v).re := by
    change (commutatorBracket 1 f v).re = _
    simp [commutatorBracket_apply]
  have hF' : (F : V → ℝ) = fun v => bracket v * (f v).re := funext hF
  have hF₀ (v : V) : 0 ≤ F v := by rw [hF]; exact mul_nonneg (bracket_pos v).le (hf₀ v)
  have hTest : (fun v => (G v : ℂ)) = (commutatorBracket (-2) g : V → ℂ) := by
    funext v
    change ((commutatorBracket (-2) g v).re : ℂ) = _
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im, commutatorBracket_apply, Complex.smul_im, hg, smul_zero]
  have hQ : ‖weakCollision J F G G‖ₑ ≤ B * (U + V₂) * M := by
    have he := weakCollision_ofReal_test J F G G.differentiable
    rw [hTest] at he
    have hn := congrArg (fun z : ℂ => ‖z‖ₑ) he
    have hs' (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
    rw [hs'] at hn
    rw [← hn, hF']
    exact hb f g hf hg
  have hM : (∫⁻ v, ENNReal.ofReal (bracket v ^ (2 + γ) * G v ^ 2)) ≤ M :=
    lintegral_sq_commutatorBracket_le (by dsimp [t]; linarith) g
  have hU : (∫⁻ v, ENNReal.ofReal (bracket v ^ (2 + γ) * F v)) ≤ U := by
    unfold U
    rw [eLpNorm_one_eq_lintegral_enorm]
    apply lintegral_mono
    intro v
    dsimp only
    rw [hF, ← mul_assoc, ← Real.rpow_add_one (bracket_pos v).ne', ← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (hf₀ v))]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (bracket_rpow_mono (by linarith)) (hf₀ v))
  change collisionDifferenceEnergyWith J (fun v => bracket v * (f v).re) G ≤
    (D + 2 * B) * (U + V₂) * M
  conv_lhs => rw [← hF']
  calc
    _ ≤ _ := hd F G hF₀
    _ ≤ D * (U + V₂) * M + 2 * (B * (U + V₂) * M) := by
      exact add_le_add (mul_le_mul' (mul_le_mul_right (hU.trans (le_add_right le_rfl)) D) hM)
        (mul_le_mul_right hQ _)
    _ = _ := by ring

/-- There exists `u : ℕ → S` such that `(∀ n v, (u n v).im = 0)` and `(∀ n v, 0 ≤ (u n v).re)` and
`(∀ n v, (u n v).re ≤ |(f v).re|)` and for every `v`, the map `fun n => (u n v).re` converges to
`|(f v).re|` at infinity. -/
private theorem exists_schwartz_approx_abs (f : S) :
    ∃ u : ℕ → S, (∀ n v, (u n v).im = 0) ∧ (∀ n v, 0 ≤ (u n v).re) ∧
      (∀ n v, (u n v).re ≤ |(f v).re|) ∧
      ∀ v, Tendsto (fun n => (u n v).re) atTop (𝓝 |(f v).re|) := by
  let F := f.postcompCLM Complex.reCLM
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  let χ (n : ℕ) : ContDiffBump (0 : V) :=
    ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let phi (n : ℕ) (v : V) := Real.sqrt (F v ^ 2 + δ n ^ 2) - δ n
  have hphi (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phi n) := by
    apply ContDiff.sub _ contDiff_const
    exact (((F.smooth ⊤).pow 2).add contDiff_const).sqrt (fun v =>
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hδ n))).ne')
  have hphi₀ (n : ℕ) (v : V) : 0 ≤ phi n v := by
    unfold phi
    apply sub_nonneg.mpr
    calc
      δ n = Real.sqrt (δ n ^ 2) := (Real.sqrt_sq (hδ n).le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hphile (n : ℕ) (v : V) : phi n v ≤ |F v| := by
    apply sub_le_iff_le_add.mpr
    have h := Real.sq_sqrt (show 0 ≤ F v ^ 2 + δ n ^ 2 by positivity)
    have he : Real.sqrt (F v ^ 2 + δ n ^ 2) ≤ |F v| + δ n := by
      apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) (hδ n).le)
      nlinarith [sq_abs (F v), mul_nonneg (abs_nonneg (F v)) (hδ n).le]
    linarith
  let u (n : ℕ) : 𝓢(V, ℝ) :=
    (HasCompactSupport.mul_right (f' := phi n) (χ n).hasCompactSupport).toSchwartzMap
      ((χ n).contDiff.mul (hphi n))
  let U (n : ℕ) : S := (u n).postcompCLM Complex.ofRealCLM
  have hu (n : ℕ) (v : V) : (U n v).re = χ n v * phi n v := rfl
  refine ⟨U, fun n v => rfl, fun n v => ?_, fun n v => ?_, fun v => ?_⟩
  · rw [hu]
    exact mul_nonneg (χ n).nonneg (hphi₀ n v)
  · rw [hu]
    exact (mul_le_of_le_one_left (hphi₀ n v) (χ n).le_one).trans (hphile n v)
  · have hχ : ∀ᶠ n : ℕ in atTop, χ n v = 1 := by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖v‖
      filter_upwards [eventually_ge_atTop N] with n hn
      apply (χ n).one_of_mem_closedBall
      rw [mem_closedBall, dist_zero_right]
      change ‖v‖ ≤ (n : ℝ) + 1
      exact hN.trans (by exact_mod_cast (show N ≤ n + 1 by omega))
    have hδlim : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hp : Tendsto (fun n => phi n v) atTop (𝓝 |F v|) := by
      have h := ((tendsto_const_nhds (x := F v ^ 2)).add (hδlim.pow 2)).sqrt.sub hδlim
      simpa only [phi, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs,
        sub_zero] using h
    refine hp.congr' ?_
    filter_upwards [hχ] with n hn
    rw [hu, hn, one_mul]

/-- Bound the square in (3.10) for a signed real Schwartz first input.
The nonnegative background in the squared integral is its absolute value. -/
theorem exists_collisionDifferenceEnergyWith_commutator_abs_le {K : CollisionKernel 3}
    {s γ : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 1 / 2 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) :
    let t := (3 * s - 1) / 2
    let J := commutatorKernel K γ (1 - s)
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f g : S, (∀ v, (g v).im = 0) →
      collisionDifferenceEnergyWith J (fun v => bracket v * |(f v).re|)
        (fun v => bracket v ^ (-2 : ℝ) * (g v).re) ≤
        A * (eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * (f v).re) 1 volume +
          eLpNorm (fun v => bracket v * (f v).re) 2 volume) *
          ‖(WeightedBesselPotentialSpace.ofSchwartz g : H t (γ / 2 + t - 1) 2)‖ₑ ^ 2 := by
  intro t J
  obtain ⟨A, hA, ha⟩ := exists_collisionDifferenceEnergyWith_commutator_le hK hfwd hs₀ hs hγ
  refine ⟨A, hA, fun f g hg => ?_⟩
  obtain ⟨u, hu, hu₀, hule, hulim⟩ := exists_schwartz_approx_abs f
  let G (v : V) := bracket v ^ (-2 : ℝ) * (g v).re
  let Z := (V × V) × sphere (0 : V) 1
  let R (x : Z) := (G (postVel x.1.1 x.1.2 x.2) - G x.1.1) ^ 2
  let a (n : ℕ) (x : Z) := ENNReal.ofReal (bracket x.1.2 * (u n x.1.2).re * R x)
  have hg' (v : V) : (commutatorBracket (-2) g v).re = G v := by
    simp only [G, commutatorBracket_apply, Complex.smul_re, smul_eq_mul]
  have hR : Measurable R := by
    have hG : Continuous G := (continuous_bracket_rpow _).mul
      (Complex.continuous_re.comp g.continuous)
    unfold R
    exact ((hG.measurable.comp (by fun_prop)).sub (hG.measurable.comp (by fun_prop))).pow_const 2
  have hma (n : ℕ) : Measurable (a n) := by
    have hU : Measurable (fun x : Z => (u n x.1.2).re) :=
      (Complex.continuous_re.measurable.comp (u n).continuous.measurable).comp (by fun_prop)
    exact (((continuous_bracket.measurable.comp (by fun_prop)).mul hU).mul hR).ennreal_ofReal
  have hlim (x : Z) : Tendsto (fun n => a n x) atTop
      (𝓝 (ENNReal.ofReal (bracket x.1.2 * |(f x.1.2).re| * R x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hulim x.1.2).const_mul _).mul_const _)
  have hbound (n : ℕ) : (∫⁻ x, a n x ∂J.collisionMeasure) ≤
      A * (eLpNorm (fun v => bracket v ^ (3 + γ + 2 * s) * (f v).re) 1 volume +
        eLpNorm (fun v => bracket v * (f v).re) 2 volume) *
        ‖(WeightedBesselPotentialSpace.ofSchwartz g : H t (γ / 2 + t - 1) 2)‖ₑ ^ 2 := by
    change collisionDifferenceEnergyWith J (fun v => bracket v * (u n v).re) G ≤ _
    rw [← funext hg']
    refine (ha (u n) g (hu n) hg (hu₀ n)).trans ?_
    gcongr <;> apply eLpNorm_mono <;> intro v <;>
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hu₀ n v)] <;>
      exact mul_le_mul_of_nonneg_left (hule n v) (abs_nonneg _)
  change (∫⁻ x, ENNReal.ofReal (bracket x.1.2 * |(f x.1.2).re| * R x) ∂J.collisionMeasure) ≤ _
  rw [show (∫⁻ x, ENNReal.ofReal (bracket x.1.2 * |(f x.1.2).re| * R x)
      ∂J.collisionMeasure) =
    ∫⁻ x, liminf (fun n => a n x) atTop ∂J.collisionMeasure from
      lintegral_congr fun x => (hlim x).liminf_eq.symm]
  exact (lintegral_liminf_le hma).trans (liminf_le_of_frequently_le'
    (Frequently.of_forall hbound))

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundTestEnergy

/-! # Moving Gaussian decay from the differentiated background to the input square

For a background `m` with `|m|, |∇m| ≤ A exp(-3|v|²/16)` (every derivative of `μ^{1/2}` qualifies),
this file bounds the symmetric integrand of the tested operator `(T(f, g, m), h)` by a
Cauchy–Schwarz splitting. The background increment `m_* h - m'_* h'` is bounded by the clipped
collision distance times Gaussians at `v_*` and `v'_*`; one Gaussian factor is moved to the input
square `(f'_* g' - f_* g)²`, where it becomes the quarter Maxwellian of the perturbative input
energy, and the remaining test moment is controlled by the non-isotropic energy `|||h|||²`.

## Main definitions

* `AMUXY.JFA.backgroundCollisionIntegrand m f g h`: the symmetric integrand
  `(f'_* g' - f_* g) (m_* h - m'_* h')` on the collision variables.

## Main results

* `IsPowerLawNonCutoff.exists_lintegral_backgroundCollisionIntegrand_le`:
  `∫ |(f'_* g' - f_* g)(m_* h - m'_* h')| dμ_K ≤ C A E(f, g)^{1/2} |||h|||`, where `E(f, g)` is
  `gaussianWeightedInputEnergy K 1 f g`, the input square weighted by `μ_*^{1/2}`.

This is the velocity estimate behind the terms of (4.4) in [AMUXY12] in which derivatives fall
on the Maxwellian factor.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "P" => (V × V) × (V × V)
local notation "G" => backgroundGaussian

/-- Bound the background collision increment by the retained velocity energy. With
`R = G_{1/8}(v_*) + G_{1/8}(v'_*)` and `δ = min(|v'_* - v_*|, 1)`, the increment
`m_* h - m'_* h'` is controlled by `A e R` times the test increment `h - h'` and the clipped
values `δ h`, `δ h'`, each with a residual Gaussian weight `G_{1/32}`. -/
private theorem AMUXY.JFA.backgroundTestDifference_energy_le {m : S} {A : ℝ} (hA : 0 ≤ A)
    (h : V → ℝ) (p : P) :
    let v := p.1.1
    let w := p.1.2
    let v' := p.2.1
    let w' := p.2.2
    let R := G (1 / 8) w + G (1 / 8) w'
    let δ := min ‖w' - w‖ 1
    let B := A * Real.exp 1
    let H := G (1 / 32)
    let x := H w' * ‖h v - h v'‖
    let y := δ * H w * ‖h v‖
    let z := δ * H w' * ‖h v'‖
    0 ≤ R → 0 ≤ δ → δ ≤ 1 →
    ‖m w'‖ ≤ B * R * H w' →
    ‖m w' - m w‖ ≤ B * R * (δ * (H w + H w')) →
    ‖h v‖ ≤ ‖h v - h v'‖ + ‖h v'‖ →
    ‖backgroundTestDifference m h p‖ ≤ B * R * (2 * x + y + z) := by
  intro v w v' w' R δ B H x y z hR hδ hδ' hAmp hInc hl
  have hsplit' : backgroundTestDifference m h p =
      m w' * (h v - h v') + (m w - m w') * h v := by
    unfold backgroundTestDifference v w v' w'
    ring
  rw [hsplit']
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_sub_rev (m w) (m w')]
  have hp₁ := mul_le_mul_of_nonneg_right hAmp (norm_nonneg (h v - h v'))
  have hp₂ := mul_le_mul_of_nonneg_right hInc (norm_nonneg (h v))
  refine (add_le_add hp₁ hp₂).trans ?_
  have hd' : δ * (H w' * ‖h v - h v'‖) ≤ H w' * ‖h v - h v'‖ :=
    mul_le_of_le_one_left (mul_nonneg (show 0 ≤ H w' from Real.exp_nonneg _)
      (norm_nonneg _)) hδ'
  have ht : δ * (H w' * ‖h v‖) ≤ x + z := calc
    _ = (δ * H w') * ‖h v‖ := by ring
    _ ≤ (δ * H w') * (‖h v - h v'‖ + ‖h v'‖) :=
      mul_le_mul_of_nonneg_left hl (mul_nonneg hδ (show 0 ≤ H w' from Real.exp_nonneg _))
    _ ≤ _ := by
      rw [mul_add, mul_assoc δ, mul_assoc δ]
      simpa only [x, z, mul_assoc] using add_le_add_left hd' (δ * (H w' * ‖h v'‖))
  calc
    _ = B * R * (x + y + δ * (H w' * ‖h v‖)) := by unfold x y; ring
    _ ≤ B * R * (x + y + (x + z)) := by gcongr
    _ = _ := by ring

/-- A test pair inherits the two Gaussian weights available for redistribution:
`|m_* h - m'_* h'|² ≤ 6 (A e)² (G_{1/8}(v_*) + G_{1/8}(v'_*))² · backgroundTestMoment h`. -/
private theorem AMUXY.JFA.sq_backgroundTestDifference_le {m : S} {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ v : V, ‖m v‖ ≤ A * G (3 / 16 : ℝ) v)
    (hd : ∀ v : V, ‖fderiv ℝ m v‖ ≤ A * G (3 / 16 : ℝ) v) (h : V → ℝ) (p : P) :
    ‖backgroundTestDifference m h p‖ ^ 2 ≤
      6 * (A * Real.exp 1) ^ 2 * (G (1 / 8) p.1.2 + G (1 / 8) p.2.2) ^ 2 *
        backgroundTestMoment h p := by
  let v := p.1.1
  let w := p.1.2
  let v' := p.2.1
  let w' := p.2.2
  let R := G (1 / 8) w + G (1 / 8) w'
  let δ := min ‖w' - w‖ 1
  let B := A * Real.exp 1
  let H := G (1 / 32)
  let x := H w' * ‖h v - h v'‖
  let y := δ * H w * ‖h v‖
  let z := δ * H w' * ‖h v'‖
  have hR : 0 ≤ R := add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hδ : 0 ≤ δ := le_min (norm_nonneg _) zero_le_one
  have hδ' : δ ≤ 1 := min_le_right _ _
  have hB : 0 ≤ B := mul_nonneg hA (Real.exp_nonneg _)
  have hsplit (u : V) : G (5 / 32) u = G (1 / 8) u * H u := by
    unfold H backgroundGaussian
    rw [← Real.exp_add]
    congr 1
    ring
  have hAmp : ‖m w'‖ ≤ B * R * H w' := by
    have ht : G (3 / 16) w' ≤ Real.exp 1 * G (5 / 32) w' := by
      unfold backgroundGaussian
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w'‖])
    rw [hsplit w'] at ht
    refine (hm w').trans ((mul_le_mul_of_nonneg_left ht hA).trans ?_)
    unfold B
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_nonneg _))
        (mul_nonneg hA (Real.exp_nonneg _))) (Real.exp_nonneg _)
  have hInc : ‖m w' - m w‖ ≤ B * R * (δ * (H w + H w')) := by
    refine (gaussianProfile_sub_le_min hA hm hd w w').trans ?_
    rw [hsplit, hsplit]
    have h₁ : G (1 / 8) w ≤ R := le_add_of_nonneg_right (Real.exp_nonneg _)
    have h₂ : G (1 / 8) w' ≤ R := le_add_of_nonneg_left (Real.exp_nonneg _)
    have hle := add_le_add
      (mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg (-(1 / 32 * ‖w‖ ^ 2))))
      (mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg (-(1 / 32 * ‖w'‖ ^ 2))))
    calc
      _ ≤ B * δ * (R * H w + R * H w') :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hB hδ)
      _ = _ := by ring
  have hl : ‖h v‖ ≤ ‖h v - h v'‖ + ‖h v'‖ := by
    simpa only [sub_add_cancel] using norm_add_le (h v - h v') (h v')
  have hE : ‖backgroundTestDifference m h p‖ ≤ B * R * (2 * x + y + z) := by
    exact @backgroundTestDifference_energy_le m A hA h p hR hδ hδ' hAmp hInc hl
  have hSq : (2 * x + y + z) ^ 2 ≤ 6 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith only [sq_nonneg (x - 2 * y), sq_nonneg (x - 2 * z), sq_nonneg (y - z)]
  have hh (u : V) : H u ^ (2 : ℕ) = G (1 / 16) u := by
    unfold H backgroundGaussian
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hd₂ : δ ^ (2 : ℕ) = min (‖w' - w‖ ^ 2) 1 := by
    rcases le_total ‖w' - w‖ 1 with h' | h'
    · rw [show δ = ‖w' - w‖ from min_eq_left h',
        min_eq_left (by simpa using pow_le_pow_left₀ (norm_nonneg _) h' 2)]
    · rw [show δ = 1 from min_eq_right h', one_pow,
        min_eq_right (by simpa using pow_le_pow_left₀ zero_le_one h' 2)]
  have hT : x ^ 2 + y ^ 2 + z ^ 2 = backgroundTestMoment h p := by
    simp only [x, y, z, mul_pow, hh, hd₂, Real.norm_eq_abs, sq_abs,
      backgroundTestMoment, v, w, v', w']
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hE 2).trans ?_
  rw [mul_pow, mul_pow]
  exact (mul_le_mul_of_nonneg_left hSq (mul_nonneg (sq_nonneg B) (sq_nonneg R))).trans_eq
    (by rw [hT]; unfold B R; ring)

/-- The symmetric integrand of the tested operator with background `m`, evaluated at the
collision variables `x = ((v, v_*), σ)`: `(f'_* g' - f_* g) (m_* h - m'_* h')`. -/
def AMUXY.JFA.backgroundCollisionIntegrand (m f g h : V → ℝ) (x : Z) : ℝ :=
  perturbationInputDifference f g (collisionPair x) * backgroundTestDifference m h (collisionPair x)

/-- The redistributed input factor is the ordinary perturbative input square
with the same quarter Maxwellian at either collision partner. -/
private theorem AMUXY.JFA.lintegral_backgroundInput_le (K : CollisionKernel 3)
    (hk : Measurable K.kin) (hb : Measurable K.ang) {f g : V → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    let c := (Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)))⁻¹
    (∫⁻ x : Z, ENNReal.ofReal (((G (1 / 8) x.1.2 + G (1 / 8)
      (postVelStar x.1.1 x.1.2 x.2)) * perturbationInputDifference f g (collisionPair x)) ^ 2)
      ∂K.collisionMeasure) ≤
        (4 * ENNReal.ofReal c) * gaussianWeightedInputEnergy K 1 f g := by
  intro c
  have hc : 0 ≤ c := by unfold c; positivity
  have he (v : V) : (G (1 / 8) v) ^ (2 : ℕ) = c * Real.sqrt (stdMaxwellian 3 v) := by
    unfold backgroundGaussian
    rw [pow_two, ← Real.exp_add, stdMaxwellian_def, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
    change _ = c * (Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * _)
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    congr 1
    ring
  let F (p : P) := ENNReal.ofReal
    (Real.sqrt (stdMaxwellian 3 p.1.2) * perturbationInputDifference f g p ^ 2)
  have hF : Measurable F := by
    simp only [F, stdMaxwellian_def, perturbationInputDifference]; fun_prop
  have hp := (continuous_collisionPair (d := 3)).measurable
  have hpre : Measurable (fun x : Z => F (collisionPair x)) := hF.comp hp
  have hpost : Measurable (fun x : Z => F (collisionPair x).swap) :=
    hF.comp (measurable_swap.comp hp)
  have hsym : (∫⁻ x : Z, F (collisionPair x).swap ∂K.collisionMeasure) =
      ∫⁻ x : Z, F (collisionPair x) ∂K.collisionMeasure := by
    change (∫⁻ x : Z, F ((Prod.swap ∘ collisionPair) x) ∂K.collisionMeasure) = _
    rw [← lintegral_map hF (measurable_swap.comp hp), ← map_collisionPair_eq K hk hb]
    exact lintegral_map hF hp
  refine (lintegral_mono (g := fun x : Z =>
    (2 * ENNReal.ofReal c) * (F (collisionPair x) + F (collisionPair x).swap)) fun x =>
      ?_).trans_eq ?_
  · let p := collisionPair x
    have hΔ : perturbationInputDifference f g p.swap = -perturbationInputDifference f g p := by
      simp only [perturbationInputDifference, Prod.fst_swap, Prod.snd_swap, neg_sub]
    have huv := sq_nonneg (G (1 / 8) p.1.2 - G (1 / 8) p.2.2)
    change _ ≤ (2 * ENNReal.ofReal c) * (F p + F p.swap)
    simp only [F, hΔ, Prod.fst_swap, neg_sq]
    rw [← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
    simp only [← ENNReal.ofReal_ofNat (n := 2)]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hc)]
    apply ENNReal.ofReal_le_ofReal
    have hle : (G (1 / 8) p.1.2 + G (1 / 8) p.2.2) ^ 2 ≤
        2 * ((G (1 / 8) p.1.2) ^ 2 + (G (1 / 8) p.2.2) ^ 2) := by nlinarith
    rw [he, he] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (perturbationInputDifference f g p))
    change ((G (1 / 8) p.1.2 + G (1 / 8) p.2.2) * perturbationInputDifference f g p) ^ 2 ≤ _
    rw [mul_pow]
    exact hmul.trans_eq (by ring)
  · have hm : Measurable (fun x : Z => F (collisionPair x) + F (collisionPair x).swap) :=
      hpre.add hpost
    rw [lintegral_const_mul _ hm, lintegral_add_left hpre, hsym, ← two_mul]
    have hF' : (∫⁻ x : Z, F (collisionPair x) ∂K.collisionMeasure) =
        gaussianWeightedInputEnergy K 1 f g := by
      simp only [gaussianWeightedInputEnergy, F, collisionPair, Pi.one_apply, one_mul]
    rw [hF']
    ring

/-- The square root of the background test moment is the corresponding Cauchy–Schwarz factor:
`|m_* h - m'_* h'| ≤ √6 A e (G_{1/8}(v_*) + G_{1/8}(v'_*)) (backgroundTestMoment h)^{1/2}`. -/
private theorem AMUXY.JFA.abs_backgroundTestDifference_le {m : S} {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ v : V, ‖m v‖ ≤ A * G (3 / 16 : ℝ) v)
    (hd : ∀ v : V, ‖fderiv ℝ m v‖ ≤ A * G (3 / 16 : ℝ) v) (h : V → ℝ) (p : P) :
    ‖backgroundTestDifference m h p‖ ≤
      (Real.sqrt 6 * (A * Real.exp 1)) * (G (1 / 8) p.1.2 + G (1 / 8) p.2.2) *
        Real.sqrt (backgroundTestMoment h p) := by
  have hx : 0 ≤ backgroundTestMoment h p := by
    unfold backgroundTestMoment backgroundGaussian
    positivity
  have hy : 0 ≤ (Real.sqrt 6 * (A * Real.exp 1)) *
      (G (1 / 8) p.1.2 + G (1 / 8) p.2.2) * Real.sqrt (backgroundTestMoment h p) := by
    unfold backgroundGaussian
    positivity
  apply le_of_sq_le_sq _ hy
  simp only [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]
  exact (sq_backgroundTestDifference_le hA hm hd h p).trans_eq (by ring)

/-- The Cauchy–Schwarz estimate for a differentiated Gaussian background.
It uses the same input square as the undifferentiated perturbation bound: one constant `C`
serves every background `m` with `|m|, |∇m| ≤ A G_{3/16}`, and
`∫ |backgroundCollisionIntegrand m f g h| dμ_K ≤ C A E(f, g)^{1/2} |||h|||` for measurable
`f, g, h` with `|||h||| < ∞`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_backgroundCollisionIntegrand_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (m : S) {A : ℝ}, 0 ≤ A →
      (∀ v : V, ‖m v‖ ≤ A * G (3 / 16 : ℝ) v) →
      (∀ v : V, ‖fderiv ℝ m v‖ ≤ A * G (3 / 16 : ℝ) v) →
      ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      nonIsotropicEnergy K h ≠ ⊤ →
      (∫⁻ x : Z, ‖backgroundCollisionIntegrand m f g h x‖ₑ ∂K.collisionMeasure) ≤
        C * ENNReal.ofReal A * (gaussianWeightedInputEnergy K 1 f g) ^ (1 / 2 : ℝ) *
          (nonIsotropicEnergy K h) ^ (1 / 2 : ℝ) := by
  obtain ⟨J, hJ, hk, _, he⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨B, hB, hTest⟩ := hJ.exists_lintegral_backgroundTestMoment_le
  let c := (Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)))⁻¹
  let C := ENNReal.ofReal (Real.sqrt 6 * Real.exp 1) *
    ((4 * ENNReal.ofReal c) ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ)
  refine ⟨C, by unfold C; finiteness, fun m {A} hA hm hd {f g h} hf hg hh hhE => ?_⟩
  have hE : nonIsotropicEnergy K h = nonIsotropicEnergy J h := by simp only [nonIsotropicEnergy, he]
  have hI : gaussianWeightedInputEnergy K 1 f g = gaussianWeightedInputEnergy J 1 f g := by
    simp only [gaussianWeightedInputEnergy, he]
  rw [he, hI, hE]
  rw [hE] at hhE
  let U (x : Z) := ENNReal.ofReal ((G (1 / 8) x.1.2 + G (1 / 8)
    (postVelStar x.1.1 x.1.2 x.2)) * ‖perturbationInputDifference f g (collisionPair x)‖)
  let W (x : Z) := ENNReal.ofReal (Real.sqrt (backgroundTestMoment h (collisionPair x)))
  let D := ENNReal.ofReal (Real.sqrt 6 * (A * Real.exp 1))
  have hU : Measurable U := by unfold U backgroundGaussian perturbationInputDifference; fun_prop
  have hW : Measurable W := by unfold W backgroundTestMoment backgroundGaussian; fun_prop
  have hpoint (x : Z) : ‖backgroundCollisionIntegrand m f g h x‖ₑ ≤ D * (U x * W x) := by
    have ht := abs_backgroundTestDifference_le hA hm hd h (collisionPair x)
    have hco := mul_le_mul_of_nonneg_left ht (norm_nonneg (perturbationInputDifference f g
      (collisionPair x)))
    rw [← ofReal_norm, backgroundCollisionIntegrand, norm_mul]
    refine (ENNReal.ofReal_le_ofReal hco).trans_eq ?_
    unfold D U W backgroundGaussian
    rw [← ENNReal.ofReal_mul (mul_nonneg (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (norm_nonneg _)), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [collisionPair]
    ring
  have hU' : (∫⁻ x : Z, U x ^ (2 : ℝ) ∂J.collisionMeasure) ≤
      (4 * ENNReal.ofReal c) * gaussianWeightedInputEnergy J 1 f g := by
    have hu (x : Z) : U x ^ (2 : ℝ) =
        ENNReal.ofReal ((G (1 / 8) x.1.2 + G (1 / 8)
          (postVelStar x.1.1 x.1.2 x.2)) ^ 2 *
            perturbationInputDifference f g (collisionPair x) ^ 2) := by
      unfold U
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (by unfold backgroundGaussian; positivity),
        mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [hu]
    simpa only [mul_pow] using lintegral_backgroundInput_le J hk hJ.measurable_angular hf hg
  have hW' : (∫⁻ x : Z, W x ^ (2 : ℝ) ∂J.collisionMeasure) ≤ B * nonIsotropicEnergy J h := by
    have hwe (x : Z) : W x ^ (2 : ℝ) = ENNReal.ofReal (backgroundTestMoment h (collisionPair x))
      := by
      have hq : 0 ≤ backgroundTestMoment h (collisionPair x) := by
        unfold backgroundTestMoment backgroundGaussian
        positivity
      unfold W
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hq]
    simp_rw [hwe]
    exact hTest hh hhE
  refine (lintegral_mono hpoint).trans ?_
  have hmUW : Measurable (fun x : Z => U x * W x) := hU.mul hW
  rw [lintegral_const_mul _ hmUW]
  refine (mul_le_mul_right (ENNReal.lintegral_mul_le_Lp_mul_Lq _
    Real.HolderConjugate.two_two hU.aemeasurable hW.aemeasurable) _).trans ?_
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine (mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow hU' hhalf)
    (ENNReal.rpow_le_rpow hW' hhalf)) _).trans_eq ?_
  have hDeq : D = ENNReal.ofReal (Real.sqrt 6 * Real.exp 1) * ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold D
    congr 1
    ring
  rw [hDeq, ENNReal.mul_rpow_of_nonneg (4 * ENNReal.ofReal c) _ hhalf,
    ENNReal.mul_rpow_of_nonneg B _ hhalf]
  unfold C
  ac_rfl

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpBackground
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundWeightCommutator

/-! # The sharp local commutator for each differentiated background

Proposition 4.7 (p. 981) also uses the weight commutator estimate of Remark 3.14 (p. 967):
`|(W̃^l Γ(f, g) - Γ(f, W̃^l g), h)|`. With a differentiated background `∂^E μ^{1/2}`, the
near-velocity part `|v - v_*| ≤ 1` of this commutator is reduced to the undifferentiated case. The
polynomial factor is split by momentum conservation (`momentumSeparated`). Each polynomial is
absorbed by Gaussian localization into the norms of the sharp local estimate in
`Trilinear/LocalCommutators/LocalBounds.lean`.

## Main result

* `IsPowerLawNonCutoff.exists_enorm_near_cutoff_background_commutator_le_sharp`: the near part of
  the weight-gain term is bounded, uniformly in the angular cutoff, by
  `A ‖f‖_{L²_r} ‖g‖_{L²_q} |||h|||` for arbitrary weights `r`, `q`.

## Proof outline

At positive angular cutoff, `integral_backgroundWeightGain_polynomial_eq_sum` writes the near
integral as a finite sum. Each term is the near weight-gain integral with background `μ^{1/2}` and
inputs `Q₁ f`, `Q₂ g`, test `Q₃ h`. The sharp near estimate of
`IsPowerLawNonCutoff.exists_enorm_near_cutoff_weightCommutator_le_sharp` bounds each term by
`L¹ ∩ L²` norms of the Gaussian-localized inputs and the `Hˢ` norm of the localized test. These are
controlled by `exists_localizedPolynomial_L1L2_le` and `exists_localizedPolynomial_sobolev_le`.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "M" => stdMaxwellian 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "Poly" => VelocityPolynomial
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)

/-! ### Gaussian localization of polynomial multiples -/

/-- Multiplication of a Schwartz function by a velocity polynomial, as a continuous linear map. -/
private def AMUXY.JFA.polynomialMultiplier (P : Poly) : S →L[ℝ] S :=
  SchwartzMap.smulLeftCLM ℝ P.eval

/-- Pointwise value of `polynomialMultiplier`: `P(v) f(v)`. -/
private theorem AMUXY.JFA.polynomialMultiplier_apply (P : Poly) (f : S) (v : V) :
    polynomialMultiplier P f v = P.eval v * f v :=
  SchwartzMap.smulLeftCLM_apply_apply P.hasTemperateGrowth_eval f v

/-- After Gaussian localization, `P f` is bounded in `L¹ ∩ L²` by any weighted `L²` norm
`‖f‖_{L²_r}`. The Gaussian absorbs both the polynomial and the weight. -/
private theorem AMUXY.JFA.exists_localizedPolynomial_L1L2_le (P : Poly) (r : ℝ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f : S,
      eLpNorm (U (polynomialMultiplier P f) : V → ℝ) 1 volume +
        eLpNorm (U (polynomialMultiplier P f) : V → ℝ) 2 volume ≤
        A * weightedVelocityEnergy r f ^ (1 / 2 : ℝ) := by
  let m := weightedSchwartzCLM (-r / 2) (P.gaussianProfile (1 / 40) (by norm_num))
  have he (f : S) : (U (polynomialMultiplier P f) : V → ℝ) =
      fun v => m v * weightedSchwartzCLM (r / 2) f v := by
    funext v
    simp only [gaussianLocalized_apply, polynomialMultiplier_apply, m,
      weightedSchwartzCLM_apply, VelocityPolynomial.gaussianProfile_apply]
    have ht : bracket v ^ (-r / 2) * bracket v ^ (r / 2) = 1 := by
      rw [← Real.rpow_add (bracket_pos _), show -r / 2 + r / 2 = 0 by ring, Real.rpow_zero]
    calc
      _ = (bracket v ^ (-r / 2) * bracket v ^ (r / 2)) *
          (M v ^ (1 / 40 : ℝ) * (P.eval v * f v)) := by rw [ht, one_mul]
      _ = _ := by ring
  let C := ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 m)
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨eLpNorm m 2 volume + C, ENNReal.add_ne_top.mpr
    ⟨(m.memLp 2 volume).eLpNorm_ne_top, hC⟩, fun f => ?_⟩
  let F := weightedSchwartzCLM (r / 2) f
  have h₁ : eLpNorm (U (polynomialMultiplier P f) : V → ℝ) 1 volume ≤
      eLpNorm m 2 volume * eLpNorm F 2 volume := by
    rw [he]
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [enorm_mul]
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V)
      Real.HolderConjugate.two_two (f := fun v => ‖m v‖ₑ) (g := fun v => ‖F v‖ₑ)
      m.continuous.measurable.enorm.aemeasurable F.continuous.measurable.enorm.aemeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
    simpa only [Pi.mul_apply, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using hh
  have h₂ : eLpNorm (U (polynomialMultiplier P f) : V → ℝ) 2 volume ≤ C * eLpNorm F 2 volume := by
    rw [he]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 F.continuous.aestronglyMeasurable
    refine ae_of_all _ fun v => ?_
    rw [enorm_mul, ← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ m v)) le_rfl
  have hF : eLpNorm F 2 volume = weightedVelocityEnergy r f ^ (1 / 2 : ℝ) := by
    simp_rw [show (F : V → ℝ) = fun v => bracket v ^ (r / 2) * f v from
      funext (weightedSchwartzCLM_apply _ _)]
    rw [eLpNorm_two_bracket_mul_eq]
    simp only [weightedVelocityEnergy, show 2 * (r / 2) = r by ring]
  exact (add_le_add h₁ h₂).trans_eq (by rw [← add_mul, hF])

/-- After Gaussian localization, `P u` is bounded in the Bessel potential space `Hˢ` by the
non-isotropic norm `|||u|||`. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_localizedPolynomial_sobolev_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (P : Poly) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ u : S,
      ‖(BesselPotentialSpace.ofSchwartz ((U (polynomialMultiplier P u)).postcompCLM
          Complex.ofRealCLM) : BesselPotentialSpace V ℂ s 2)‖ₑ ≤
        A * nonIsotropicEnergy K u ^ (1 / 2 : ℝ) := by
  let a : ℝ := 1 / 80
  have ha : 0 < a := by norm_num [a]
  let m := P.gaussianProfile a ha
  let F := SchwartzMap.smulLeftCLM ℝ (m : V → ℝ)
  obtain ⟨C, hC, hC'⟩ := hK.exists_gaussianLocalized_sobolev_le_of_pos a ha
  obtain ⟨b₀, hb₀, hlim⟩ := hK.grazing_asymptotic
  obtain ⟨J, hJ, hj, hkin, he, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  have hlim' : Tendsto (fun θ => θ ^ (2 + 2 * s) * J.ang (Real.cos θ)) (𝓝[>] 0) (𝓝 b₀) := by
    simpa only [hAng] using hlim
  obtain ⟨B, hB, t, ht, htπ, d, hd, hlo⟩ := exists_hasAngularTailBound_and_local_lower_of_tendsto
    J hJ.s_pos hb₀ hJ.measurable_angular hJ.angular_mass_finite hlim'
  obtain ⟨D, hD, h⟩ := hB.exists_nonIsotropicEnergy_mul_schwartz_le (by decide)
    hJ.s_pos.le hJ.s_lt_one (by linarith [hJ.neg_three_lt_gamma, hJ.s_pos] : -(3 :
      ℝ) < γ + 2 * s) hj hkin ht htπ hd hlo m
  refine ⟨C * D ^ (1 / 2 : ℝ), by finiteness, fun u => ?_⟩
  have hF : (F u : V → ℝ) = fun v => m v * u v :=
    funext (SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth u)
  have hU : U (polynomialMultiplier P u) = gaussianLocalized a ha (F u) := by
    ext v
    simp only [gaussianLocalized_apply, polynomialMultiplier_apply, hF,
      m, VelocityPolynomial.gaussianProfile_apply]
    have hpow : M v ^ (1 / 40 : ℝ) = M v ^ a * M v ^ a := by
      rw [← Real.rpow_add (stdMaxwellian_pos _), show a + a = 1 / 40 by norm_num [a]]
    rw [hpow]
    ring
  have hE (v : V → ℝ) : nonIsotropicEnergy J v = nonIsotropicEnergy K v := by
    unfold nonIsotropicEnergy
    rw [he]
  have hD' : nonIsotropicEnergy K (F u) ≤ D * nonIsotropicEnergy K u := by
    rw [hF, ← hE, ← hE]
    exact h u u.continuous.measurable
  have hp := ENNReal.rpow_le_rpow hD' (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hp
  rw [hU]
  exact (hC' (F u)).trans ((mul_le_mul' le_rfl hp).trans_eq (by rw [mul_assoc]))

/-! ### Momentum separation of the near weight-gain integral -/

/-- At positive angular cutoff, the near-velocity weight-gain integral with background
`∂^E μ^{1/2} = P μ^{1/2}` is the finite sum, over `P.momentumSeparated`, of the integrals with
background `μ^{1/2}` and polynomially multiplied fields. -/
private theorem AMUXY.JFA.integral_backgroundWeightGain_polynomial_eq_sum
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hε : 0 < ε)
    (ℓ : ℝ) (E : List V) (P : Poly)
    (hP : ∀ v, maxwellianDerivative E v = P.eval v * M v ^ (1 / 2 : ℝ)) (f g h : S) :
    let J := K.angularTruncation ε
    let A : Set Z := {x | ‖x.1.1 - x.1.2‖ ≤ 1}
    (∫ x in A, backgroundWeightGain ℓ (maxwellianDerivative E) f g h x ∂J.collisionMeasure) =
      (P.momentumSeparated.map fun q =>
        ∫ x in A, backgroundWeightGain ℓ (maxwellianDerivative [])
          (polynomialMultiplier q.1 f) (polynomialMultiplier q.2.1 g) (polynomialMultiplier q.2.2
            h) x
          ∂J.collisionMeasure).sum := by
  intro J A
  let l := P.momentumSeparated
  let F (q : Poly × Poly × Poly) :=
    backgroundWeightGain ℓ (maxwellianDerivative []) (polynomialMultiplier q.1 f)
      (polynomialMultiplier q.2.1 g) (polynomialMultiplier q.2.2 h)
  have hF (q : Poly × Poly × Poly) : IntegrableOn (F q) A J.collisionMeasure :=
    (hK.testedCollisionT_cutoff_commutator_eq hε ℓ (maxwellianDerivative [])
      (polynomialMultiplier q.1 f) (polynomialMultiplier q.2.1 g) (polynomialMultiplier q.2.2
        h)).1.integrableOn
  have he (x : Z) : backgroundWeightGain ℓ (maxwellianDerivative E) f g h x =
      (l.map fun q => F q x).sum := by
    let v := x.1.1
    let w := x.1.2
    let v' := postVel v w x.2
    let w' := postVelStar v w x.2
    let b := f w * g v * M w' ^ (1 / 2 : ℝ) * h v' * (bracket v' ^ ℓ - bracket v ^ ℓ)
    let R (q : Poly × Poly × Poly) := q.1.eval w * q.2.1.eval v * q.2.2.eval v'
    have hm : w + v = w' + v' := by
      rw [add_comm w v, add_comm w' v']
      exact (postVel_add_postVelStar v w x.2).symm
    have hsum : P.eval w' = (l.map R).sum := P.eval_eq_momentumSeparated hm
    have hFlat (q : Poly × Poly × Poly) : F q x = b * R q := by
      simp only [F, backgroundWeightGain, collisionPair, polynomialMultiplier_apply,
        maxwellianDerivative, List.foldr_nil, stdMaxwellianPowerRealSchwartz_apply]
      simp only [b, R, v, w, v', w']
      ring
    have hCoeff : backgroundWeightGain ℓ (maxwellianDerivative E) f g h x = b * P.eval w' := by
      simp only [backgroundWeightGain, collisionPair, hP, b, v, w, v', w']
      ring
    rw [hCoeff, hsum]
    simp_rw [hFlat]
    generalize l = l'
    induction l' with
    | nil => simp
    | cons q l' ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
  simp_rw [he]
  change (∫ x, (l.map fun q => F q x).sum ∂J.collisionMeasure.restrict A) =
    (l.map fun q => ∫ x, F q x ∂J.collisionMeasure.restrict A).sum
  exact (integral_list_map l F (fun q _ => hF q)).2

/-! ### The near commutator with differentiated background -/

/-- The near-velocity term in Remark 3.14 (p. 967) with a differentiated background. Both inputs can
carry arbitrary velocity weights because all three fields are Gaussian localized in the sharp
near-velocity estimate. The bound is uniform in the angular cutoff `ε`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_near_cutoff_background_commutator_le_sharp
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (E : List V) (r q : ℝ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ f g h : S,
      ‖∫ x : Z in {x | ‖x.1.1 - x.1.2‖ ≤ 1},
        backgroundWeightGain ℓ (maxwellianDerivative E) f g h x
          ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤
        A * weightedVelocityEnergy r f ^ (1 / 2 : ℝ) *
          weightedVelocityEnergy q g ^ (1 / 2 : ℝ) * nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨P, hP⟩ := exists_maxwellianDerivative_polynomial E
  obtain ⟨A, hA, hNear⟩ := hK.exists_enorm_near_cutoff_weightCommutator_le_sharp hβ ℓ hℓ
  choose B hB hFirst using fun P : Poly => exists_localizedPolynomial_L1L2_le P r
  choose C hC hSecond using fun P : Poly => exists_localizedPolynomial_L1L2_le P q
  choose D hD hTest using fun P : Poly => hK.exists_localizedPolynomial_sobolev_le P
  let l := P.momentumSeparated
  let c (q : Poly × Poly × Poly) := A * B q.1 * C q.2.1 * D q.2.2
  have hc (q : Poly × Poly × Poly) : c q ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA (hB _)) (hC _)) (hD _)
  have hFin : (l.map c).sum ≠ ⊤ := by
    generalize l = l'
    induction l' with
    | nil => simp
    | cons i l' ih => exact ENNReal.add_ne_top.mpr ⟨hc i, ih⟩
  refine ⟨(l.map c).sum, hFin, fun {ε} hε f g h => ?_⟩
  let J := K.angularTruncation ε
  let N : Set Z := {x | ‖x.1.1 - x.1.2‖ ≤ 1}
  let F (q : Poly × Poly × Poly) := ∫ x : Z in N, backgroundWeightGain ℓ (maxwellianDerivative [])
    (polynomialMultiplier q.1 f) (polynomialMultiplier q.2.1 g) (polynomialMultiplier q.2.2 h) x
    ∂J.collisionMeasure
  let X := weightedVelocityEnergy r f ^ (1 / 2 : ℝ)
  let Y := weightedVelocityEnergy q g ^ (1 / 2 : ℝ)
  let H := nonIsotropicEnergy K h ^ (1 / 2 : ℝ)
  have hTerm (q : Poly × Poly × Poly) :
      ‖F q‖ₑ ≤ c q * X * Y * H := by
    have ht := hNear hε (polynomialMultiplier q.1 f) (polynomialMultiplier q.2.1 g)
      (polynomialMultiplier q.2.2 h)
    have he : F q = ∫ x : Z in N,
        polynomialMultiplier q.1 f x.1.2 * polynomialMultiplier q.2.1 g x.1.1 *
          perturbationTest (polynomialMultiplier q.2.2 h) (collisionPair x).2 *
          (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ) ∂J.collisionMeasure := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [backgroundWeightGain, perturbationTest, maxwellianDerivative, List.foldr_nil,
          stdMaxwellianPowerRealSchwartz_apply, Real.sqrt_eq_rpow]
        ring
    rw [he]
    have h₂ : eLpNorm (U (polynomialMultiplier q.2.1 g)) 2 volume ≤ C q.2.1 * Y :=
      le_add_self.trans (hSecond q.2.1 g)
    exact ht.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (hFirst q.1 f)) h₂)
      (hTest q.2.2 h)).trans_eq (by dsimp only [c, X, Y, H]; ac_rfl))
  rw [integral_backgroundWeightGain_polynomial_eq_sum hK hε ℓ E P hP f g h]
  change ‖(l.map F).sum‖ₑ ≤ (l.map c).sum * X * Y * H
  generalize l = l'
  induction l' with
  | nil => simp
  | cons i l' ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact (enorm_add_le _ _).trans (add_le_add (hTerm i) ih)

end KineticTheory.Boltzmann

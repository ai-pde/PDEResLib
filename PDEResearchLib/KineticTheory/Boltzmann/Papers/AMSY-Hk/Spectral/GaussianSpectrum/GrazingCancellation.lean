import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.GrazingFourier
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.GaussianRemainder
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing

/-!
# Lemma 2.3 of AMSY: positive and negative parts and the cancellation lemma

AMSY, Lemma 2.3 and the first half of (4.7). With `H = µ^{-1/2} h`,

  `∫ B₂ µ⋆ µ (H′ - H)² = 2 ∫ B₂ (µ⋆ h² - µ⋆^{1/2} µ′⋆^{1/2} h h′)`
  `                  ≥ 2 Σ_{g = h^±} ∫ B₂ (µ⋆ g² - µ⋆ g g′)`
  `                  = Σ_{g = h^±} [∫ B₂ µ⋆ (g′ - g)² - ∫ B₂ µ⋆ (g′² - g²)]`,

by the pre/post exchange, `h h′ ≤ h⁺ h⁺′ + h⁻ h⁻′`, and `2 µ⋆^{1/2} µ′⋆^{1/2} ≤ µ⋆ + µ′⋆` on the
nonnegative products `g g′` (the "Cauchy–Schwarz inequality" of the paper). The last term is the
cancellation lemma (ADVW Lemma 1, the paper's (2.10)): `∫ B₂ µ⋆ (g′² - g²)` is bounded by the second
angular moment `‖θ² b₂‖` times `∫ ⟨v⟩^γ g²`. The left side is `2 P(h)`, `P` the single-particle
form `particleDirichletForm` (AMUXY JFA (2012), §2.2).

The paper's chain is an identity of absolutely convergent integrals only for a cutoff kernel. Here
the inequality is proved pointwise after symmetrization by the pre/post exchange, in extended
nonnegative reals (no integrability is needed), the cancellation term is estimated at each
angular cutoff `θ > η`, and `η → 0` by monotone convergence.

## Main definitions

* `grazingMoment K ε = ∫_0^ε sin²(θ/2) sin θ b(cos θ) dθ`, the paper's `‖θ² b₂‖_{L¹_θ}` (up to the
  factor `|S¹|` and the comparison `sin(θ/2) ≤ θ/2`).

## Main results

* `grazingMoment_le`: `‖θ² b₂‖ ≲ ε^{2-2s}` (tail bound).
* `lintegral_posPart_negPart_le`: the symmetrized positivity reduction (no integrability).
* `collisionDifferenceEnergyWith_posPart_add_negPart_le`: the reduction with the cancellation
  term, `N(f⁺) + N(f⁻) ≤ 2 P(f) + C ‖θ² b₂‖ ∫ ⟨v⟩^γ f²`.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1
/-- Local notation for `Vel 3 × Vel 3`. -/
local notation "P" => Vel 3 × Vel 3
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : Vel 3 => Real.sqrt (stdMaxwellian 3 v)

/-! ### The second angular moment of `b₂` -/

/-- The second angular moment `∫_0^ε sin²(θ/2) sin θ b(cos θ) dθ` of `b₂ = b 1_{θ ≤ ε}`
(AMSY's `‖θ² b₂‖_{L¹_θ}`, with `sin²(θ/2) = (1 - cos θ)/2`). -/
def grazingMoment (K : CollisionKernel 3) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc 0 ε, ENNReal.ofReal ((1 - Real.cos θ) / 2) *
    ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ))

/-- `‖θ² b₂‖ ≤ (C/(4 - 4s)) ε^{2-2s}` from the tail bound. -/
theorem grazingMoment_le {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs : s < 1) {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi) :
    grazingMoment K ε ≤ C * ENNReal.ofReal (1 / 4 * (2 / (2 - 2 * s) * ε ^ (2 - 2 * s))) := by
  have hm := h.lintegral_Ioc_rpow_mul_le (d := 3) (a := 2) two_pos (by linarith) hε
  simp only [show (3 : ℕ) - 2 = 1 from rfl, pow_one] at hm
  calc grazingMoment K ε ≤ ∫⁻ θ in Ioc 0 ε, ENNReal.ofReal (1 / 4) *
        (ENNReal.ofReal (θ ^ (2 : ℝ)) * ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun θ _ => ?_
        have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
        calc _ ≤ ENNReal.ofReal (1 / 4 * θ ^ (2 : ℝ)) *
              ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ)) :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (by rw [Real.rpow_two]; linarith)) _
          _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
    _ = ENNReal.ofReal (1 / 4) * ∫⁻ θ in Ioc 0 ε, ENNReal.ofReal (θ ^ (2 : ℝ)) *
          ENNReal.ofReal (Real.sin θ * K.ang (Real.cos θ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / 4) * (C * ENNReal.ofReal (2 / (2 - 2 * s) * ε ^ (2 - 2 * s))) :=
        mul_le_mul_right hm _
    _ = _ := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by norm_num)]

/-! ### The positivity reduction -/

/-- The pointwise inequality behind the reduction to `h^±`, after symmetrization by the
pre/post exchange: with `x^± = (±a)⁺`, `y^± = (±a′)⁺` and Maxwellian weights `m, m′ ≥ 0`. -/
private theorem posPart_reduction_pointwise {m m' a a' : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m') :
    (m * (max a' 0 - max a 0) ^ 2 + m * max a 0 ^ 2 +
        (m * (max (-a') 0 - max (-a) 0) ^ 2 + m * max (-a) 0 ^ 2)) +
      (m' * (max a 0 - max a' 0) ^ 2 + m' * max a' 0 ^ 2 +
        (m' * (max (-a) 0 - max (-a') 0) ^ 2 + m' * max (-a') 0 ^ 2)) ≤
    ((Real.sqrt m' * a' - Real.sqrt m * a) ^ 2 + (Real.sqrt m * a - Real.sqrt m' * a') ^ 2) +
      ((m * max a' 0 ^ 2 + m * max (-a') 0 ^ 2) + (m' * max a 0 ^ 2 + m' * max (-a) 0 ^ 2)) := by
  set xp := max a 0
  set xn := max (-a) 0
  set yp := max a' 0
  set yn := max (-a') 0
  have hxp : 0 ≤ xp := le_max_right _ _
  have hxn : 0 ≤ xn := le_max_right _ _
  have hyp : 0 ≤ yp := le_max_right _ _
  have hyn : 0 ≤ yn := le_max_right _ _
  have ha : a = xp - xn := by
    rcases le_total 0 a with h | h
    · simp only [xp, xn, max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · simp only [xp, xn, max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have ha' : a' = yp - yn := by
    rcases le_total 0 a' with h | h
    · simp only [yp, yn, max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · simp only [yp, yn, max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have hx0 : xp * xn = 0 := by
    rcases le_total 0 a with h | h
    · simp only [xn, max_eq_right (neg_nonpos.2 h), mul_zero]
    · simp only [xp, max_eq_right h, zero_mul]
  have hy0 : yp * yn = 0 := by
    rcases le_total 0 a' with h | h
    · simp only [yn, max_eq_right (neg_nonpos.2 h), mul_zero]
    · simp only [yp, max_eq_right h, zero_mul]
  set r := Real.sqrt m
  set r' := Real.sqrt m'
  have hm2 : m = r * r := (Real.mul_self_sqrt hm).symm
  have hm2' : m' = r' * r' := (Real.mul_self_sqrt hm').symm
  rw [hm2, hm2', ha, ha']
  have hr : 0 ≤ r := Real.sqrt_nonneg m
  have hr' : 0 ≤ r' := Real.sqrt_nonneg m'
  have hcross : 0 ≤ (r - r') ^ 2 * (xp * yp + xn * yn) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hmix : 0 ≤ r * r' * (xp * yn + xn * yp) := by positivity
  have e1 : r * r * (xp * xn) = 0 := by rw [hx0, mul_zero]
  have e2 : r' * r' * (yp * yn) = 0 := by rw [hy0, mul_zero]
  nlinarith [hcross, hmix, e1, e2]

/-- Integrands of the reduction on collision pairs `p = ((v, v⋆), (v′, v⋆′))`. -/
private def reductionLeft (f : Vel 3 → ℝ) (p : P × P) : ℝ≥0∞ :=
  ENNReal.ofReal (stdMaxwellian 3 p.1.2 * (max (f p.2.1) 0 - max (f p.1.1) 0) ^ 2) +
    ENNReal.ofReal (stdMaxwellian 3 p.1.2 * max (f p.1.1) 0 ^ 2) +
  (ENNReal.ofReal (stdMaxwellian 3 p.1.2 * (max (-f p.2.1) 0 - max (-f p.1.1) 0) ^ 2) +
    ENNReal.ofReal (stdMaxwellian 3 p.1.2 * max (-f p.1.1) 0 ^ 2))

/-- The sum of the squared particle test difference and the Maxwellian-weighted squares of the
positive and negative parts. -/
private def reductionRight (f : Vel 3 → ℝ) (p : P × P) : ℝ≥0∞ :=
  ENNReal.ofReal (particleTestDifference f p ^ 2) +
    (ENNReal.ofReal (stdMaxwellian 3 p.1.2 * max (f p.2.1) 0 ^ 2) +
      ENNReal.ofReal (stdMaxwellian 3 p.1.2 * max (-f p.2.1) 0 ^ 2))

/-- `reductionLeft f p + reductionLeft f p.swap` is bounded above by `reductionRight f p +
reductionRight f p.swap`. -/
private theorem reduction_pointwise (f : Vel 3 → ℝ) (p : P × P) :
    reductionLeft f p + reductionLeft f p.swap ≤ reductionRight f p + reductionRight f p.swap := by
  have hm := (stdMaxwellian_pos p.1.2).le
  have hm' := (stdMaxwellian_pos p.2.2).le
  have h := posPart_reduction_pointwise (a := f p.1.1) (a' := f p.2.1) hm hm'
  have h4 {w x y z : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      ENNReal.ofReal w + ENNReal.ofReal x + (ENNReal.ofReal y + ENNReal.ofReal z) =
        ENNReal.ofReal (w + x + (y + z)) := by
    rw [ENNReal.ofReal_add (add_nonneg hw hx) (add_nonneg hy hz), ENNReal.ofReal_add hw hx,
      ENNReal.ofReal_add hy hz]
  have h3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      ENNReal.ofReal x + (ENNReal.ofReal y + ENNReal.ofReal z) =
        ENNReal.ofReal (x + (y + z)) := by
    rw [ENNReal.ofReal_add hx (add_nonneg hy hz), ENNReal.ofReal_add hy hz]
  simp only [reductionLeft, reductionRight, Prod.fst_swap, Prod.snd_swap, particleTestDifference,
    perturbationTest]
  rw [h4 (by positivity) (by positivity) (by positivity) (by positivity),
    h4 (by positivity) (by positivity) (by positivity) (by positivity),
    h3 (by positivity) (by positivity) (by positivity),
    h3 (by positivity) (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_le_of_eq h ?_)
  ring

/-- If `f` is measurable, then `reductionLeft f` is measurable. -/
private theorem measurable_reductionLeft {f : Vel 3 → ℝ} (hf : Measurable f) :
    Measurable (reductionLeft f) := by
  have hμ : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  unfold reductionLeft; fun_prop

/-- If `f` is measurable, then `reductionRight f` is measurable. -/
private theorem measurable_reductionRight {f : Vel 3 → ℝ} (hf : Measurable f) :
    Measurable (reductionRight f) := by
  have hμ : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hq : Measurable fun v : Vel 3 => Real.sqrt (stdMaxwellian 3 v) := hμ.sqrt
  unfold reductionRight particleTestDifference perturbationTest; fun_prop

/-- Pre/post exchange for nonnegative integrands of the collision pair. -/
theorem lintegral_collisionPair_swap_eq (J : CollisionKernel 3) (hk : Measurable J.kin)
    (hb : Measurable J.ang) {F : P × P → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (collisionPair x).swap ∂J.collisionMeasure =
      ∫⁻ x, F (collisionPair x) ∂J.collisionMeasure := by
  have hP := (continuous_collisionPair (d := 3)).measurable
  change ∫⁻ x, F ((Prod.swap ∘ collisionPair) x) ∂J.collisionMeasure = _
  rw [← lintegral_map hF (continuous_swap.measurable.comp hP), ← map_collisionPair_eq J hk hb,
    lintegral_map hF hP]

/-- The Maxwellian loss energy `∫ µ⋆ g² dµ_B`. -/
def maxwellLossEnergy (J : CollisionKernel 3) (g : Vel 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * g x.1.1 ^ 2) ∂J.collisionMeasure

/-- The Maxwellian gain energy `∫ µ⋆ g′² dµ_B`. -/
def maxwellGainEnergy (J : CollisionKernel 3) (g : Vel 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * g (postVel x.1.1 x.1.2 x.2) ^ 2)
    ∂J.collisionMeasure

/-- **The reduction to the positive and negative parts** (AMSY, proof of Lemma 2.3), for any
collision kernel and without integrability: with `N(g) = ∫ µ⋆ (g′ - g)²`,
`N(f⁺) + N(f⁻) + ∫ µ⋆ (f⁺² + f⁻²) ≤ 2 P(f) + ∫ µ⋆ (f⁺′² + f⁻′²)`, `P` the single-particle form. -/
theorem collisionDifferenceEnergyWith_posPart_negPart_add_le (J : CollisionKernel 3)
    (hk : Measurable J.kin) (hb : Measurable J.ang) {f : Vel 3 → ℝ} (hf : Measurable f) :
    collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (f v) 0) +
        collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (-f v) 0) +
      (maxwellLossEnergy J (fun v => max (f v) 0) + maxwellLossEnergy J (fun v => max (-f v) 0))
      ≤ 2 * particleDirichletForm J f +
        (maxwellGainEnergy J (fun v => max (f v) 0) +
          maxwellGainEnergy J (fun v => max (-f v) 0)) := by
  have hP := (continuous_collisionPair (d := 3)).measurable
  have hL := measurable_reductionLeft hf
  have hR := measurable_reductionRight hf
  have hμ : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hsum : ∫⁻ x, reductionLeft f (collisionPair x) ∂J.collisionMeasure ≤
      ∫⁻ x, reductionRight f (collisionPair x) ∂J.collisionMeasure := by
    have h2 : (2 : ℝ≥0∞) * ∫⁻ x, reductionLeft f (collisionPair x) ∂J.collisionMeasure ≤
        2 * ∫⁻ x, reductionRight f (collisionPair x) ∂J.collisionMeasure := by
      rw [two_mul, two_mul]
      nth_rewrite 2 [← lintegral_collisionPair_swap_eq J hk hb hL]
      nth_rewrite 2 [← lintegral_collisionPair_swap_eq J hk hb hR]
      rw [← lintegral_add_left (show Measurable fun x => reductionLeft f (collisionPair x) from
        hL.comp hP), ← lintegral_add_left (show Measurable fun x =>
          reductionRight f (collisionPair x) from hR.comp hP)]
      exact lintegral_mono fun x => reduction_pointwise f (collisionPair x)
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2
  have hleft : ∫⁻ x, reductionLeft f (collisionPair x) ∂J.collisionMeasure =
      collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (f v) 0) +
        maxwellLossEnergy J (fun v => max (f v) 0) +
      (collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (-f v) 0) +
        maxwellLossEnergy J (fun v => max (-f v) 0)) := by
    unfold collisionDifferenceEnergyWith maxwellLossEnergy
    simp only [reductionLeft, collisionPair]
    rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_add_left (by fun_prop)]
  have hright : ∫⁻ x, reductionRight f (collisionPair x) ∂J.collisionMeasure =
      2 * particleDirichletForm J f +
        (maxwellGainEnergy J (fun v => max (f v) 0) +
          maxwellGainEnergy J (fun v => max (-f v) 0)) := by
    have hpt : Measurable fun x : Z =>
        ENNReal.ofReal (particleTestDifference f (collisionPair x) ^ 2) :=
      ((measurable_particleTestDifference hf).comp hP).pow_const 2 |>.ennreal_ofReal
    unfold particleDirichletForm maxwellGainEnergy
    rw [← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2) = 1 by
      rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)], one_mul]
    simp only [reductionRight]
    rw [lintegral_add_left hpt, lintegral_add_left (by fun_prop)]
    rfl
  rw [hleft, hright] at hsum
  calc _ = collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (f v) 0) +
        maxwellLossEnergy J (fun v => max (f v) 0) +
      (collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (-f v) 0) +
        maxwellLossEnergy J (fun v => max (-f v) 0)) := by ring
    _ ≤ _ := hsum

/-! ### The cancellation lemma for the Maxwellian partner -/

/-- Assume `0 ≤ γ`, `γ ≤ 1`, and `θ ∈ Icc 0 (Real.pi / 2)`. Then `(Real.cos (θ / 2))⁻¹ ^ 3 *
(Real.cos (θ / 2))⁻¹ ^ γ - 1` is bounded above by `8 * ((1 - Real.cos θ) / 2)` and `(Real.cos (θ /
2))⁻¹ ^ 3 * (Real.cos (θ / 2))⁻¹ ^ γ - 1` is nonnegative. -/
private theorem cos_half_rpow_sub_one_le {γ θ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    (Real.cos (θ / 2))⁻¹ ^ 3 * (Real.cos (θ / 2))⁻¹ ^ γ - 1 ≤ 8 * ((1 - Real.cos θ) / 2) ∧
      0 ≤ (Real.cos (θ / 2))⁻¹ ^ 3 * (Real.cos (θ / 2))⁻¹ ^ γ - 1 := by
  set c := Real.cos (θ / 2)
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hsq : c ^ 2 = 1 / 2 + Real.cos θ / 2 := by
    rw [Real.cos_sq (θ / 2), show 2 * (θ / 2) = θ by ring]
  have hc2 : 1 / 2 ≤ c ^ 2 := by
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [hsq]; linarith
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hcθ : (1 - Real.cos θ) / 2 = 1 - c ^ 2 := by rw [hsq]; ring
  have hi1 : 1 ≤ c⁻¹ := one_le_inv_iff₀.2 ⟨hc0, hc1⟩
  have hγle : c⁻¹ ^ γ ≤ c⁻¹ := by
    calc c⁻¹ ^ γ ≤ c⁻¹ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hi1 hγ'
      _ = c⁻¹ := Real.rpow_one _
  have hγge : 1 ≤ c⁻¹ ^ γ := Real.one_le_rpow hi1 hγ
  have h3 : 1 ≤ c⁻¹ ^ 3 := one_le_pow₀ hi1
  constructor
  · rw [hcθ]
    have hc4 : c⁻¹ ^ 3 * c⁻¹ = (c ^ 4)⁻¹ := by rw [← pow_succ, inv_pow]
    calc c⁻¹ ^ 3 * c⁻¹ ^ γ - 1 ≤ c⁻¹ ^ 3 * c⁻¹ - 1 := by gcongr
      _ = (1 - c ^ 4) / c ^ 4 := by rw [hc4]; field_simp
      _ ≤ 8 * (1 - c ^ 2) := by
          rw [div_le_iff₀ (by positivity)]
          have hc4' : 1 / 4 ≤ c ^ 4 := by nlinarith
          have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hc4' h1c]
  · nlinarith [mul_le_mul h3 hγge zero_le_one (by positivity)]

/-- The truncated cancellation kernel of the power kernel `r^γ b₂` is at most
`8 |S¹| r^γ ‖θ² b₂‖`. -/
theorem cancellationKernel_grazing_le {K : CollisionKernel 3} (hb0 : Measurable K.ang)
    {γ ε η r : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hfin : grazingMoment K ε ≠ ⊤) :
    cancellationKernel 3 (fun u t => u ^ γ * (grazingKernel K ε).ang t) η r ≤
      UnitSphereArea.unitSphereArea (3 - 1) * (8 * r ^ γ * (grazingMoment K ε).toReal) := by
  unfold cancellationKernel
  refine mul_le_mul_of_nonneg_left ?_ (UnitSphereArea.unitSphereArea_nonneg _)
  set b := (grazingKernel K ε).ang
  let F (θ : ℝ) : ℝ := 8 * r ^ γ * ((1 - Real.cos θ) / 2 * (Real.sin θ * b (Real.cos θ)))
  have hpt (θ : ℝ) (hθ : θ ∈ Ioc η (Real.pi / 2)) :
      cancellationIntegrand 3 (fun u t => u ^ γ * b t) r θ ≤ F θ ∧
        0 ≤ cancellationIntegrand 3 (fun u t => u ^ γ * b t) r θ := by
    have hθ' : θ ∈ Icc 0 (Real.pi / 2) := ⟨hη.trans hθ.1.le, hθ.2⟩
    have hc0 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ'.1, Real.pi_pos], by linarith [hθ'.2, Real.pi_pos]⟩
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1
      (by linarith [hθ'.2, Real.pi_pos])
    have hb : 0 ≤ b (Real.cos θ) := (grazingKernel K ε).ang_nonneg _
    have he : cancellationIntegrand 3 (fun u t => u ^ γ * b t) r θ =
        r ^ γ * (Real.sin θ * b (Real.cos θ)) *
          ((Real.cos (θ / 2))⁻¹ ^ 3 * (Real.cos (θ / 2))⁻¹ ^ γ - 1) := by
      have hdiv : (r / Real.cos (θ / 2)) ^ γ = r ^ γ * (Real.cos (θ / 2))⁻¹ ^ γ := by
        rw [Real.div_rpow hr hc0.le, Real.inv_rpow hc0.le, div_eq_mul_inv]
      unfold cancellationIntegrand
      beta_reduce
      rw [hdiv, show (3 : ℕ) - 2 = 1 from rfl, pow_one]
      ring
    obtain ⟨h1, h2⟩ := cos_half_rpow_sub_one_le hγ hγ' hθ'
    rw [he]
    have hA : 0 ≤ r ^ γ * (Real.sin θ * b (Real.cos θ)) :=
      mul_nonneg (Real.rpow_nonneg hr _) (mul_nonneg hsin hb)
    exact ⟨(mul_le_mul_of_nonneg_left h1 hA).trans_eq (by simp only [F]; ring),
      mul_nonneg hA h2⟩
  have hbm : Measurable b := measurable_grazingKernel_ang ε hb0
  let I (θ : ℝ) : ℝ := (1 - Real.cos θ) / 2 * (Real.sin θ * b (Real.cos θ))
  have hIm : Measurable I := by unfold I; fun_prop
  have hI0 (θ : ℝ) (hθ : θ ∈ Ioc η (Real.pi / 2)) : 0 ≤ I θ :=
    mul_nonneg (by linarith [Real.cos_le_one θ]) (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (hη.trans hθ.1.le) (by linarith [hθ.2, Real.pi_pos])) ((grazingKernel K ε).ang_nonneg _))
  have hIle : ∫⁻ θ in Ioc η (Real.pi / 2), ENNReal.ofReal (I θ) ≤ grazingMoment K ε := by
    unfold grazingMoment
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun θ => ?_
    by_cases hθ : θ ∈ Ioc η (Real.pi / 2)
    · rw [indicator_of_mem hθ]
      have hθ0 : 0 ≤ θ := hη.trans hθ.1.le
      have hθπ : θ ≤ Real.pi := by linarith [hθ.2, Real.pi_pos]
      simp only [I, b]
      rw [grazingKernel_ang_cos ⟨hθ0, hθπ⟩]
      split_ifs with hεθ
      · simp
      · have hmem : θ ∈ Ioc 0 ε := ⟨hη.trans_lt hθ.1, not_lt.1 hεθ⟩
        rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul (by linarith [Real.cos_le_one θ])]
    · rw [indicator_of_notMem hθ]; exact zero_le
  have hIi : IntegrableOn I (Ioc η (Real.pi / 2)) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hIm.aestronglyMeasurable ?_).1
      (ne_top_of_le_ne_top hfin hIle)
    exact (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => hI0 θ hθ
  calc ∫ θ in Ioc η (Real.pi / 2), cancellationIntegrand 3 (fun u t => u ^ γ * b t) r θ
      ≤ ∫ θ in Ioc η (Real.pi / 2), 8 * r ^ γ * I θ := by
        refine integral_mono_of_nonneg ?_ (hIi.const_mul _) ?_
        · exact (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => (hpt θ hθ).2
        · exact (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => (hpt θ hθ).1
    _ = 8 * r ^ γ * ∫ θ in Ioc η (Real.pi / 2), I θ := integral_const_mul _ _
    _ ≤ 8 * r ^ γ * (grazingMoment K ε).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioc).mono
          fun θ hθ => hI0 θ hθ) hIm.aestronglyMeasurable]
        exact ENNReal.toReal_mono hfin hIle

/-- Assume `0 ≤ γ`, `γ ≤ 1`, `0 ≤ η`, and `0 ≤ r`. Then `cancellationKernel 3 (fun u t => u ^ γ *
(grazingKernel K ε).ang t) η r` is nonnegative. -/
theorem cancellationKernel_grazing_nonneg {K : CollisionKernel 3} {γ ε η r : ℝ} (hγ : 0 ≤ γ)
    (hγ' : γ ≤ 1) (hη : 0 ≤ η) (hr : 0 ≤ r) :
    0 ≤ cancellationKernel 3 (fun u t => u ^ γ * (grazingKernel K ε).ang t) η r := by
  unfold cancellationKernel
  refine mul_nonneg (UnitSphereArea.unitSphereArea_nonneg _)
    (setIntegral_nonneg measurableSet_Ioc fun θ hθ => ?_)
  have hθ' : θ ∈ Icc 0 (Real.pi / 2) := ⟨hη.trans hθ.1.le, hθ.2⟩
  have hc0 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ'.1, Real.pi_pos], by linarith [hθ'.2, Real.pi_pos]⟩
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1
    (by linarith [hθ'.2, Real.pi_pos])
  have hdiv : (r / Real.cos (θ / 2)) ^ γ = r ^ γ * (Real.cos (θ / 2))⁻¹ ^ γ := by
    rw [Real.div_rpow hr hc0.le, Real.inv_rpow hc0.le, div_eq_mul_inv]
  have he : cancellationIntegrand 3 (fun u t => u ^ γ * (grazingKernel K ε).ang t) r θ =
      r ^ γ * (Real.sin θ * (grazingKernel K ε).ang (Real.cos θ)) *
        ((Real.cos (θ / 2))⁻¹ ^ 3 * (Real.cos (θ / 2))⁻¹ ^ γ - 1) := by
    unfold cancellationIntegrand
    beta_reduce
    rw [hdiv, show (3 : ℕ) - 2 = 1 from rfl, pow_one]
    ring
  rw [he]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr _) (mul_nonneg hsin
    ((grazingKernel K ε).ang_nonneg _))) (cos_half_rpow_sub_one_le hγ hγ' hθ').2

/-- The unit sphere centered at the origin of `Vel 3`. -/
local notation "S" => sphere (0 : Vel 3) 1

/-- The truncated grazing collision weight at fixed partner `v⋆`. -/
def grazingWeight (K : CollisionKernel 3) (γ ε η : ℝ) (vs : Vel 3) (p : Vel 3 × S) : ℝ :=
  ‖p.1 - vs‖ ^ γ *
    ((maxwellGrazingKernel K ε).angularTruncation η).ang (⟪p.1 - vs, (p.2 : Vel 3)⟫ / ‖p.1 - vs‖)

/-- `grazingWeight K γ ε η vs p` is nonnegative. -/
theorem grazingWeight_nonneg (K : CollisionKernel 3) (γ ε η : ℝ) (vs : Vel 3)
    (p : Vel 3 × S) : 0 ≤ grazingWeight K γ ε η vs p :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (CollisionKernel.ang_nonneg _ _)

/-- If `K.ang` is measurable, then `grazingWeight K γ ε η vs` is measurable. -/
theorem measurable_grazingWeight {K : CollisionKernel 3} (hb0 : Measurable K.ang)
    (γ ε η : ℝ) (vs : Vel 3) : Measurable (grazingWeight K γ ε η vs) := by
  have hb : Measurable ((maxwellGrazingKernel K ε).angularTruncation η).ang :=
    (maxwellGrazingKernel K ε).measurable_angularTruncation_ang
      (measurable_grazingKernel_ang ε hb0) η
  unfold grazingWeight
  exact (by fun_prop : Measurable fun p : Vel 3 × S => ‖p.1 - vs‖ ^ γ).mul (hb.comp (by fun_prop))

/-- The loss integral at a fixed partner is bounded by the angular mass of the truncation. -/
theorem lintegral_grazingWeight_loss_le {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) {γ ε η : ℝ} (hη : 0 < η) {g : Vel 3 → ℝ}
    (hg : Measurable g) (vs : Vel 3) :
    ∫⁻ w : Vel 3 × S, ENNReal.ofReal (grazingWeight K γ ε η vs w) *
        ENNReal.ofReal (g w.1 ^ 2) ∂(volume.prod (sphereMeasure 3)) ≤
      C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * η ^ (-2 * s)) *
        ∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2) := by
  set K' := maxwellGrazingKernel K ε
  have hK't : HasAngularTailBound K' s C := hasAngularTailBound_maxwellGrazingKernel h ε
  set T : ℝ≥0∞ := C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * η ^ (-2 * s))
  have hT : ∀ᵐ v : Vel 3 ∂volume, ∫⁻ σ : S, ENNReal.ofReal ((K'.angularTruncation η).ang
      (⟪v - vs, (σ : Vel 3)⟫ / ‖v - vs‖)) ∂sphereMeasure 3 ≤ T := by
    filter_upwards [Measure.ae_ne volume vs] with v hv
    have he : ‖‖v - vs‖⁻¹ • (v - vs)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hv)
    simpa only [inner_div_norm_eq_inner_inv_smul] using
      hK't.lintegral_sphere_angularTruncation_le (by norm_num) he hη
  have hm : Measurable fun w : Vel 3 × S => ENNReal.ofReal (grazingWeight K γ ε η vs w) *
      ENNReal.ofReal (g w.1 ^ 2) :=
    (measurable_grazingWeight h.measurable_ang γ ε η vs).ennreal_ofReal.mul
      ((hg.comp measurable_fst).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [hT] with v hv
  have hpt (σ : S) : ENNReal.ofReal (grazingWeight K γ ε η vs (v, σ)) *
      ENNReal.ofReal (g (v, σ).1 ^ 2) = ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2) *
      ENNReal.ofReal ((K'.angularTruncation η).ang (⟪v - vs, (σ : Vel 3)⟫ / ‖v - vs‖)) := by
    rw [← ENNReal.ofReal_mul (grazingWeight_nonneg K γ ε η vs _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
    congr 1
    simp only [grazingWeight, K']
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
  exact mul_le_mul_left hv _

/-- **Cancellation at a fixed partner** (ADVW Lemma 1 with `f = g²`): the gain integral of `g²`
exceeds the loss integral by at most `8 |S¹| ‖θ² b₂‖ ∫ |v - v⋆|^γ g²`. -/
theorem lintegral_grazingWeight_gain_le {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) {γ ε η : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hεπ : ε ≤ Real.pi / 2) (hη : 0 < η) (hfin : grazingMoment K ε ≠ ⊤) {g : Vel 3 → ℝ}
    (hg : Measurable g) (vs : Vel 3)
    (hW : ∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2) ≠ ⊤) :
    ∫⁻ p : Vel 3 × S, ENNReal.ofReal (grazingWeight K γ ε η vs p) *
        ENNReal.ofReal (g (postVel p.1 vs p.2) ^ 2) ∂(volume.prod (sphereMeasure 3)) ≤
      ∫⁻ p : Vel 3 × S, ENNReal.ofReal (grazingWeight K γ ε η vs p) *
          ENNReal.ofReal (g p.1 ^ 2) ∂(volume.prod (sphereMeasure 3)) +
        ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * (8 * (grazingMoment K ε).toReal))
          * ∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2) := by
  set W := grazingWeight K γ ε η vs
  set K' := maxwellGrazingKernel K ε
  have hK'f : IsForwardSupported K' := isForwardSupported_maxwellGrazingKernel K hεπ
  have hK't : HasAngularTailBound K' s C := hasAngularTailBound_maxwellGrazingKernel h ε
  have hb' : Measurable K'.ang := hK't.measurable_ang
  have hWm : Measurable W := measurable_grazingWeight h.measurable_ang γ ε η vs
  let p : Vel 3 → ℝ := fun v => g v ^ 2
  have hp : Measurable p := hg.pow_const 2
  let Φ : Vel 3 → ℝ := fun v => ‖v - vs‖ ^ γ * g v ^ 2
  have hΦm : Measurable Φ := by unfold Φ; fun_prop
  have hΦi : Integrable Φ :=
    (lintegral_ofReal_ne_top_iff_integrable hΦm.aestronglyMeasurable (ae_of_all _ fun v =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))).1 hW
  -- the loss is integrable
  have hloss : Integrable (fun x : Vel 3 × S => W x * p x.1) (volume.prod (sphereMeasure 3)) := by
    let T : ℝ≥0∞ := C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * η ^ (-2 * s))
    have hT : ∀ᵐ v : Vel 3 ∂volume, ∫⁻ σ : S, ENNReal.ofReal ((K'.angularTruncation η).ang
        (⟪v - vs, (σ : Vel 3)⟫ / ‖v - vs‖)) ∂sphereMeasure 3 ≤ T := by
      filter_upwards [Measure.ae_ne volume vs] with v hv
      have he : ‖‖v - vs‖⁻¹ • (v - vs)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hv)
      simpa only [inner_div_norm_eq_inner_inv_smul] using
        hK't.lintegral_sphere_angularTruncation_le (by norm_num) he hη
    have hm : Measurable fun x : Vel 3 × S => W x * p x.1 := hWm.mul (hp.comp measurable_fst)
    refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ fun x =>
      mul_nonneg (grazingWeight_nonneg K γ ε η vs x) (sq_nonneg _))).1 ?_
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top (b := T * ∫⁻ v, ENNReal.ofReal (Φ v)) (by finiteness) ?_
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [hT] with v hv
    have hpt (σ : S) : ENNReal.ofReal (W (v, σ) * p v) = ENNReal.ofReal (Φ v) *
        ENNReal.ofReal ((K'.angularTruncation η).ang (⟪v - vs, (σ : Vel 3)⟫ / ‖v - vs‖)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
      congr 1
      simp only [W, grazingWeight, p]
      ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
    exact mul_le_mul_left hv _
  -- the gain is integrable, through the change of variables `v ↦ v′`
  let B : ℝ → ℝ → ℝ := fun u t => if t < 0 then 0 else u ^ γ * K'.ang t
  have hpow : Measurable fun w : ℝ × ℝ => w.1 ^ γ := by fun_prop
  have hB : Measurable (Function.uncurry B) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
      (hpow.mul (hb'.comp measurable_snd))
  have hBf : ∀ u t, t < 0 → B u t = 0 := fun u t ht => if_pos ht
  have hWB (x : Vel 3 × S) : Boltzmann.angularTruncation B η ‖x.1 - vs‖
      (⟪x.1 - vs, (x.2 : Vel 3)⟫ / ‖x.1 - vs‖) = W x := by
    set t := ⟪x.1 - vs, (x.2 : Vel 3)⟫ / ‖x.1 - vs‖
    have hguard : B ‖x.1 - vs‖ t = ‖x.1 - vs‖ ^ γ * K'.ang t := by
      by_cases ht : t < 0
      · have hlo : -1 ≤ t := (abs_le.mp (abs_inner_div_norm_le_one (x.1 - vs)
          (norm_eq_of_mem_sphere x.2))).1
        simp [B, ht, hK'f.ang_eq_zero ⟨hlo, ht⟩]
      · exact if_neg ht
    simp only [W, grazingWeight, Boltzmann.angularTruncation, CollisionKernel.angularTruncation,
      hguard]
    split_ifs <;> simp [t, K']
  have hmass : IntegrableOn (fun θ => Real.sin θ * K'.ang (Real.cos θ)) (Ioc η (Real.pi / 2)) := by
    have hm : Measurable fun θ => Real.sin θ * K'.ang (Real.cos θ) := by fun_prop
    refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable ?_).1 ?_
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => mul_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (hη.le.trans hθ.1.le)
          (by linarith [hθ.2, Real.pi_pos])) (K'.ang_nonneg _)
    · rcases le_or_gt η Real.pi with hηπ | hηπ
      · refine ne_top_of_le_ne_top (by finiteness : C * ENNReal.ofReal (η ^ (-2 * s)) ≠ ⊤) ?_
        refine (lintegral_mono_set (Ioc_subset_Ioc_right
          (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos]))).trans ?_
        simpa only [show (3 : ℕ) - 2 = 1 from rfl, pow_one] using
          hK't.lintegral_Ioc_le η ⟨hη, hηπ⟩
      · rw [Ioc_eq_empty (not_lt.2 (by linarith [Real.pi_pos])), Measure.restrict_empty,
          lintegral_zero_measure]
        exact ENNReal.zero_ne_top
  have hgain : Integrable (fun x : Vel 3 × S => W x * p (postVel x.1 vs x.2))
      (volume.prod (sphereMeasure 3)) := by
    have hiff := integrable_angularTruncation_mul_postVel_iff (d := 3) (by norm_num) hB hBf hη.le
      hp vs
    refine (hiff.2 ?_).congr (ae_of_all _ fun x => by simp only [hWB x])
    have hdom : Integrable
        (fun w : Vel 3 × ℝ => (5 * Φ w.1) * (Real.sin w.2 * K'.ang (Real.cos w.2)))
        (volume.prod (volume.restrict (Ioc η (Real.pi / 2)))) :=
      Integrable.mul_prod (f := fun v => 5 * Φ v) (g := fun θ => Real.sin θ * K'.ang (Real.cos θ))
        (hΦi.const_mul 5) hmass
    have hmeas : Measurable fun w : Vel 3 × ℝ => p w.1 * cancellationGain 3 B ‖w.1 - vs‖ w.2 := by
      have hcg := measurable_cancellationGain (d := 3) hB
      have hpair : Measurable fun w : Vel 3 × ℝ => (‖w.1 - vs‖, w.2) := by fun_prop
      have h2 : Measurable fun w : Vel 3 × ℝ => cancellationGain 3 B ‖w.1 - vs‖ w.2 := by
        have h3 := hcg.comp hpair
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using h3
      have h1 : Measurable fun w : Vel 3 × ℝ => p w.1 := hp.comp measurable_fst
      exact Measurable.mul (f := fun w : Vel 3 × ℝ => p w.1)
        (g := fun w : Vel 3 × ℝ => cancellationGain 3 B ‖w.1 - vs‖ w.2) h1 h2
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    · have hae : ∀ᵐ (w : Vel 3 × ℝ) ∂(volume.prod (volume.restrict (Ioc η (Real.pi / 2)))),
          w.2 ∈ Ioc η (Real.pi / 2) :=
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Vel 3)))).ae
          (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with w hw
      have hθ' : w.2 ∈ Icc 0 (Real.pi / 2) := ⟨hη.le.trans hw.1.le, hw.2⟩
      have hc0 : 0 < Real.cos (w.2 / 2) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ'.1, Real.pi_pos], by linarith [hθ'.2, Real.pi_pos]⟩
      have hcos : ¬ Real.cos w.2 < 0 := not_lt.2 (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hθ'.1, Real.pi_pos], hθ'.2⟩)
      have hsin : 0 ≤ Real.sin w.2 := Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1
        (by linarith [hθ'.2, Real.pi_pos])
      obtain ⟨h1, h2⟩ := cos_half_rpow_sub_one_le hγ hγ' hθ'
      have h5 : (Real.cos (w.2 / 2))⁻¹ ^ 3 * (Real.cos (w.2 / 2))⁻¹ ^ γ ≤ 5 := by
        linarith [Real.neg_one_le_cos w.2]
      have hr : 0 ≤ ‖w.1 - vs‖ := norm_nonneg _
      have hdiv : (‖w.1 - vs‖ / Real.cos (w.2 / 2)) ^ γ =
          ‖w.1 - vs‖ ^ γ * (Real.cos (w.2 / 2))⁻¹ ^ γ := by
        rw [Real.div_rpow hr hc0.le, Real.inv_rpow hc0.le, div_eq_mul_inv]
      have hval : p w.1 * cancellationGain 3 B ‖w.1 - vs‖ w.2 =
          (g w.1 ^ 2 * ‖w.1 - vs‖ ^ γ) * (Real.sin w.2 * K'.ang (Real.cos w.2)) *
            ((Real.cos (w.2 / 2))⁻¹ ^ 3 * (Real.cos (w.2 / 2))⁻¹ ^ γ) := by
        simp only [p, cancellationGain, B, if_neg hcos, hdiv,
          show (3 : ℕ) - 2 = 1 from rfl, pow_one]
        ring
      have hA : 0 ≤ (g w.1 ^ 2 * ‖w.1 - vs‖ ^ γ) * (Real.sin w.2 * K'.ang (Real.cos w.2)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr _))
          (mul_nonneg hsin (K'.ang_nonneg _))
      rw [hval, Real.norm_of_nonneg (mul_nonneg hA (by linarith))]
      calc _ ≤ (g w.1 ^ 2 * ‖w.1 - vs‖ ^ γ) * (Real.sin w.2 * K'.ang (Real.cos w.2)) * 5 :=
            mul_le_mul_of_nonneg_left h5 hA
        _ = _ := by simp only [Φ]; ring
  -- the cancellation lemma at the fixed partner
  have hid := integral_cutoff_productDifference_eq_cancellationKernel (d := 3) (by norm_num)
    hK'f hb' hη.le (fun r => r ^ γ) (by fun_prop) vs hp hgain hloss
  set c : ℝ := UnitSphereArea.unitSphereArea (3 - 1) * (8 * (grazingMoment K ε).toReal)
  have hc : 0 ≤ c := mul_nonneg (UnitSphereArea.unitSphereArea_nonneg _)
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  have hS : (∫ v, p v * cancellationKernel 3 (fun u t => u ^ γ * K'.ang t) η ‖v - vs‖) ≤
      c * ∫ v, Φ v := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun v => mul_nonneg (sq_nonneg _)
      (cancellationKernel_grazing_nonneg hγ hγ' hη.le (norm_nonneg _)))
      (hΦi.const_mul c) (ae_of_all _ fun v => ?_)
    have hle := cancellationKernel_grazing_le h.measurable_ang hγ hγ' hη.le (norm_nonneg (v - vs))
      hfin (ε := ε)
    calc p v * cancellationKernel 3 (fun u t => u ^ γ * K'.ang t) η ‖v - vs‖ ≤
          p v * (UnitSphereArea.unitSphereArea (3 - 1) *
            (8 * ‖v - vs‖ ^ γ * (grazingMoment K ε).toReal)) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = c * Φ v := by simp only [c, Φ, p]; ring
  have hprod : (∫ v, ∫ σ, W (v, σ) * (p (postVel v vs σ) - p v) ∂sphereMeasure 3) =
      (∫ x, W x * p (postVel x.1 vs x.2) ∂(volume.prod (sphereMeasure 3))) -
        ∫ x, W x * p x.1 ∂(volume.prod (sphereMeasure 3)) := by
    rw [← integral_sub hgain hloss]
    rw [integral_prod _ ((hgain.sub hloss).congr (ae_of_all _ fun x => by
      simp only [Pi.sub_apply]))]
    simp only [mul_sub]
  have hineq : (∫ x, W x * p (postVel x.1 vs x.2) ∂(volume.prod (sphereMeasure 3))) ≤
      (∫ x, W x * p x.1 ∂(volume.prod (sphereMeasure 3))) + c * ∫ v, Φ v := by
    have hid' : (∫ v, ∫ σ, W (v, σ) * (p (postVel v vs σ) - p v) ∂sphereMeasure 3) =
        ∫ v, p v * cancellationKernel 3 (fun u t => u ^ γ * K'.ang t) η ‖v - vs‖ := hid
    linarith [hid'.trans_le hS]
  have hconv (F : Vel 3 × S → ℝ) (hF : Integrable F (volume.prod (sphereMeasure 3)))
      (hF0 : ∀ x, 0 ≤ F x) :
      ∫⁻ x, ENNReal.ofReal (F x) ∂(volume.prod (sphereMeasure 3)) =
        ENNReal.ofReal (∫ x, F x ∂(volume.prod (sphereMeasure 3))) :=
    (ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hF0)).symm
  have hW0 := grazingWeight_nonneg K γ ε η vs
  calc ∫⁻ x : Vel 3 × S, ENNReal.ofReal (W x) * ENNReal.ofReal (g (postVel x.1 vs x.2) ^ 2)
          ∂(volume.prod (sphereMeasure 3))
        = ENNReal.ofReal (∫ x, W x * p (postVel x.1 vs x.2) ∂(volume.prod (sphereMeasure 3))) := by
          rw [← hconv _ hgain fun x => mul_nonneg (hW0 x) (sq_nonneg _)]
          exact lintegral_congr fun x => (ENNReal.ofReal_mul (hW0 x)).symm
      _ ≤ ENNReal.ofReal ((∫ x, W x * p x.1 ∂(volume.prod (sphereMeasure 3))) +
            c * ∫ v, Φ v) := ENNReal.ofReal_le_ofReal hineq
      _ = _ := by
          rw [ENNReal.ofReal_add (integral_nonneg fun x => mul_nonneg (hW0 x) (sq_nonneg _))
            (mul_nonneg hc (integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg
              (norm_nonneg _) _) (sq_nonneg _))), ENNReal.ofReal_mul hc,
            ← hconv _ hloss fun x => mul_nonneg (hW0 x) (sq_nonneg _),
            ofReal_integral_eq_lintegral_ofReal hΦi (ae_of_all _ fun v => mul_nonneg
              (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
          congr 1
          exact lintegral_congr fun x => ENNReal.ofReal_mul (hW0 x)

/-- `((v, v⋆), σ) ↦ (v⋆, (v, σ))`, the partner slices of the collision variables. -/
private def partnerSlices : Z ≃ᵐ Vel 3 × (Vel 3 × S) :=
  ((MeasurableEquiv.prodComm : (Vel 3 × Vel 3) ≃ᵐ (Vel 3 × Vel 3)).prodCongr
    (MeasurableEquiv.refl S)).trans MeasurableEquiv.prodAssoc

/-- `partnerSlices` pushes `(volume.prod volume).prod (sphereMeasure 3)` forward to `volume.prod
(volume.prod (sphereMeasure 3))`. -/
private theorem measurePreserving_partnerSlices :
    MeasurePreserving partnerSlices ((volume.prod volume).prod (sphereMeasure 3))
      (volume.prod (volume.prod (sphereMeasure 3))) :=
  (measurePreserving_prodAssoc volume volume (sphereMeasure 3)).comp
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod (MeasurePreserving.id _))

/-- Integrals against the truncated grazing collision measure, sliced by the partner `v⋆`. -/
theorem lintegral_truncatedGrazing_eq {K : CollisionKernel 3} (hb0 : Measurable K.ang)
    {J : CollisionKernel 3} {γ ε η : ℝ} (hJk : ∀ r ≥ 0, J.kin r = r ^ γ)
    (hJa : J.ang = (grazingKernel K ε).ang) {H : Z → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x ∂(J.angularTruncation η).collisionMeasure =
      ∫⁻ vs, ∫⁻ w : Vel 3 × S, ENNReal.ofReal (grazingWeight K γ ε η vs w) * H ((w.1, vs), w.2)
        ∂(volume.prod (sphereMeasure 3)) := by
  let D (x : Z) := ENNReal.ofReal ((J.angularTruncation η).B (x.1.1 - x.1.2) x.2)
  have hDx (x : Z) : D x = ENNReal.ofReal (grazingWeight K γ ε η x.1.2 (x.1.1, x.2)) := by
    simp only [D, grazingWeight, CollisionKernel.B]
    rw [show (J.angularTruncation η).kin = J.kin from rfl, hJk _ (norm_nonneg _)]
    simp only [CollisionKernel.angularTruncation, maxwellGrazingKernel, hJa]
  have hDm : Measurable D := by
    rw [show D = fun x => ENNReal.ofReal (grazingWeight K γ ε η x.1.2 (x.1.1, x.2)) from
      funext hDx]
    have hb : Measurable ((maxwellGrazingKernel K ε).angularTruncation η).ang :=
      (maxwellGrazingKernel K ε).measurable_angularTruncation_ang
        (measurable_grazingKernel_ang ε hb0) η
    unfold grazingWeight
    exact ((by fun_prop : Measurable fun x : Z => ‖x.1.1 - x.1.2‖ ^ γ).mul
      (hb.comp (by fun_prop))).ennreal_ofReal
  change ∫⁻ x, H x ∂(((volume : Measure (Vel 3)).prod volume).prod (sphereMeasure 3)).withDensity D
    = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hDm hH,
    ← measurePreserving_partnerSlices.symm.lintegral_comp (hDm.mul hH),
    lintegral_prod (fun z => (D * H) (partnerSlices.symm z))
      ((hDm.mul hH).comp (partnerSlices.symm.measurable)).aemeasurable]
  refine lintegral_congr fun vs => lintegral_congr fun w => ?_
  simp only [Pi.mul_apply, hDx]
  rfl

/-- If `0 ≤ γ` and `weightedVelocityEnergy γ g ≠ ⊤`, then `∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g
v ^ 2)` is finite. -/
private theorem lintegral_norm_sub_rpow_mul_sq_ne_top {γ : ℝ} (hγ : 0 ≤ γ) {g : Vel 3 → ℝ}
    (hW : weightedVelocityEnergy γ g ≠ ⊤) (vs : Vel 3) :
    ∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2) ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (b := ENNReal.ofReal ((2 * bracket vs) ^ γ) * weightedVelocityEnergy γ g) (by finiteness) ?_
  unfold weightedVelocityEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [one_le_bracket vs]) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0v := one_le_bracket v
  have h0s := one_le_bracket vs
  have hn : ‖v - vs‖ ≤ 2 * bracket vs * bracket v := by
    have h1 := norm_sub_le v vs
    have h2 := norm_le_bracket v
    have h3 := norm_le_bracket vs
    nlinarith
  calc ‖v - vs‖ ^ γ * g v ^ 2 ≤ (2 * bracket vs * bracket v) ^ γ * g v ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hn hγ) (sq_nonneg _)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

/-- `∫ µ(v⋆) ∫ |v - v⋆|^γ g(v)² dv dv⋆ ≤ C_µ ∫ ⟨v⟩^γ g²` (Tonelli and the Gaussian convolution). -/
private theorem lintegral_stdMaxwellian_mul_le {γ : ℝ} {Cμ : ℝ≥0∞}
    (hconv : ∀ w : Vel 3, ∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ * stdMaxwellian 3 v) ≤
      Cμ * ENNReal.ofReal (bracket w ^ γ)) {g : Vel 3 → ℝ} (hg : Measurable g) :
    ∫⁻ vs, ENNReal.ofReal (stdMaxwellian 3 vs) * ∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2) ≤
      Cμ * weightedVelocityEnergy γ g := by
  have hμm : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hj2 : Measurable fun p : Vel 3 × Vel 3 =>
      ENNReal.ofReal (stdMaxwellian 3 p.1) * ENNReal.ofReal (‖p.2 - p.1‖ ^ γ * g p.2 ^ 2) := by
    fun_prop
  calc ∫⁻ vs, ENNReal.ofReal (stdMaxwellian 3 vs) *
        ∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2)
      = ∫⁻ vs, ∫⁻ v, ENNReal.ofReal (stdMaxwellian 3 vs) *
          ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2) := lintegral_congr fun vs =>
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ v, ∫⁻ vs, ENNReal.ofReal (stdMaxwellian 3 vs) *
          ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2) := lintegral_lintegral_swap hj2.aemeasurable
    _ = ∫⁻ v, ENNReal.ofReal (g v ^ 2) *
          ∫⁻ vs, ENNReal.ofReal (‖vs - v‖ ^ γ * stdMaxwellian 3 vs) := by
        refine lintegral_congr fun v => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun vs => ?_
        rw [← ENNReal.ofReal_mul (stdMaxwellian_pos vs).le, ← ENNReal.ofReal_mul (sq_nonneg _),
          norm_sub_rev v vs]
        ring_nf
    _ ≤ ∫⁻ v, ENNReal.ofReal (g v ^ 2) * (Cμ * ENNReal.ofReal (bracket v ^ γ)) :=
        lintegral_mono fun v => mul_le_mul_right (hconv v) _
    _ = Cμ * weightedVelocityEnergy γ g := by
        unfold weightedVelocityEnergy
        have hm : Measurable fun v : Vel 3 => ENNReal.ofReal (bracket v ^ γ * g v ^ 2) :=
          ((continuous_bracket_rpow (E := Vel 3) γ).measurable.mul (hg.pow_const 2)).ennreal_ofReal
        rw [← lintegral_const_mul'' Cμ hm.aemeasurable]
        refine lintegral_congr fun v => ?_
        rw [ENNReal.ofReal_mul (bracket_rpow_nonneg v γ)]
        ring

/-- **The reduction to `h^±` with the cancellation lemma** (AMSY, proof of Lemma 2.3 and the first
part of (4.7)): for a kernel `Φ(|u|) = |u|^γ` (`0 ≤ γ ≤ 1`) with angular part `b₂ = b 1_{θ ≤ ε}`,

  `N(f⁺) + N(f⁻) ≤ 2 P(f) + A ‖θ² b₂‖ ∫ ⟨v⟩^γ f²`,

with `N(g) = ∫ µ⋆ (g′ - g)²`, `P` the single-particle form and `A` depending only on `γ`. -/
theorem exists_collisionDifferenceEnergyWith_posPart_add_negPart_le {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ' : γ ≤ 1) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0},
      HasAngularTailBound K s C → ∀ {J : CollisionKernel 3} {ε : ℝ},
      (∀ r ≥ 0, J.kin r = r ^ γ) → J.ang = (grazingKernel K ε).ang → Measurable J.kin →
      ε ≤ Real.pi / 2 → grazingMoment K ε ≠ ⊤ → ∀ {f : Vel 3 → ℝ}, Measurable f →
      weightedVelocityEnergy γ f ≠ ⊤ →
      collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (f v) 0) +
          collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (-f v) 0) ≤
        2 * particleDirichletForm J f + A * grazingMoment K ε * weightedVelocityEnergy γ f := by
  obtain ⟨Cμ, hCμ, hconv⟩ :=
    exists_lintegral_norm_sub_rpow_mul_stdMaxwellian_le (d := 3) γ (by push_cast; linarith)
  refine ⟨ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * 8) * Cμ, by finiteness,
    fun {K s C} h {J ε} hJk hJa hJkm hεπ hfin {f} hf hW => ?_⟩
  have hμm : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hb0 := h.measurable_ang
  have hJb : Measurable J.ang := hJa ▸ measurable_grazingKernel_ang ε hb0
  set fp : Vel 3 → ℝ := fun v => max (f v) 0
  set fn : Vel 3 → ℝ := fun v => max (-f v) 0
  have hfp : Measurable fp := by fun_prop
  have hfn : Measurable fn := by fun_prop
  have hWsplit : weightedVelocityEnergy γ fp + weightedVelocityEnergy γ fn =
      weightedVelocityEnergy γ f := by
    unfold weightedVelocityEnergy
    have hbr := (continuous_bracket_rpow (E := Vel 3) γ).measurable
    rw [← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun v => ?_
    have hb := bracket_rpow_nonneg v γ
    rw [← ENNReal.ofReal_add (mul_nonneg hb (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))]
    congr 1
    simp only [fp, fn]
    rcases le_total 0 (f v) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have hWp : weightedVelocityEnergy γ fp ≠ ⊤ :=
    ne_top_of_le_ne_top hW (hWsplit ▸ le_self_add)
  have hWn : weightedVelocityEnergy γ fn ≠ ⊤ :=
    ne_top_of_le_ne_top hW (hWsplit ▸ le_add_self)
  set c : ℝ := UnitSphereArea.unitSphereArea (3 - 1) * (8 * (grazingMoment K ε).toReal)
  have hc_eq : ENNReal.ofReal c =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * 8) * grazingMoment K ε := by
    rw [show c = UnitSphereArea.unitSphereArea (3 - 1) * 8 * (grazingMoment K ε).toReal by
      simp only [c]; ring, ENNReal.ofReal_mul (mul_nonneg (UnitSphereArea.unitSphereArea_nonneg _)
        (by norm_num)), ENNReal.ofReal_toReal hfin]
  -- the gain bound at every cutoff
  have hgain (η : ℝ) (hη : 0 < η) {g : Vel 3 → ℝ} (hg : Measurable g)
      (hWg : weightedVelocityEnergy γ g ≠ ⊤) :
      maxwellGainEnergy (J.angularTruncation η) g ≤
        maxwellLossEnergy (J.angularTruncation η) g +
          ENNReal.ofReal c * (Cμ * weightedVelocityEnergy γ g) := by
    unfold maxwellGainEnergy maxwellLossEnergy
    rw [lintegral_truncatedGrazing_eq hb0 hJk hJa (by fun_prop),
      lintegral_truncatedGrazing_eq hb0 hJk hJa (by fun_prop)]
    have hstep (vs : Vel 3) : ∫⁻ w : Vel 3 × S, ENNReal.ofReal (grazingWeight K γ ε η vs w) *
        ENNReal.ofReal (stdMaxwellian 3 vs * g (postVel w.1 vs w.2) ^ 2)
          ∂(volume.prod (sphereMeasure 3)) ≤
        ∫⁻ w : Vel 3 × S, ENNReal.ofReal (grazingWeight K γ ε η vs w) *
          ENNReal.ofReal (stdMaxwellian 3 vs * g w.1 ^ 2) ∂(volume.prod (sphereMeasure 3)) +
        ENNReal.ofReal (stdMaxwellian 3 vs) * (ENNReal.ofReal c *
          ∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2)) := by
      have hμ0 := (stdMaxwellian_pos vs).le
      simp_rw [ENNReal.ofReal_mul hμ0, mul_left_comm (ENNReal.ofReal (grazingWeight K γ ε η vs _))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_add]
      exact mul_le_mul_right (lintegral_grazingWeight_gain_le h hγ hγ' hεπ hη hfin hg vs
        (lintegral_norm_sub_rpow_mul_sq_ne_top hγ hWg vs)) _
    refine (lintegral_mono hstep).trans ?_
    have hjoint : Measurable fun p : Vel 3 × (Vel 3 × S) =>
        ENNReal.ofReal (grazingWeight K γ ε η p.1 p.2) *
          ENNReal.ofReal (stdMaxwellian 3 p.1 * g p.2.1 ^ 2) := by
      have hb : Measurable ((maxwellGrazingKernel K ε).angularTruncation η).ang :=
        (maxwellGrazingKernel K ε).measurable_angularTruncation_ang
          (measurable_grazingKernel_ang ε hb0) η
      have h2 : Measurable fun p : Vel 3 × (Vel 3 × S) =>
          ENNReal.ofReal (stdMaxwellian 3 p.1 * g p.2.1 ^ 2) := by fun_prop
      have hn : Measurable fun p : Vel 3 × (Vel 3 × S) => ‖p.2.1 - p.1‖ ^ γ := by fun_prop
      unfold grazingWeight
      exact ((hn.mul (hb.comp (by fun_prop))).ennreal_ofReal).mul h2
    rw [lintegral_add_left hjoint.lintegral_prod_right']
    refine add_le_add (le_of_eq rfl) ?_
    simp_rw [mul_left_comm (ENNReal.ofReal (stdMaxwellian 3 _)) (ENNReal.ofReal c)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    exact lintegral_stdMaxwellian_mul_le hconv hg
  -- the loss energy is finite at every cutoff
  have hloss (η : ℝ) (hη : 0 < η) {g : Vel 3 → ℝ} (hg : Measurable g)
      (hWg : weightedVelocityEnergy γ g ≠ ⊤) :
      maxwellLossEnergy (J.angularTruncation η) g ≠ ⊤ := by
    unfold maxwellLossEnergy
    rw [lintegral_truncatedGrazing_eq hb0 hJk hJa (by fun_prop)]
    set T := C * ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * η ^ (-2 * s))
    refine ne_top_of_le_ne_top (b := T * (Cμ * weightedVelocityEnergy γ g)) (by finiteness) ?_
    calc _ = ∫⁻ vs, ENNReal.ofReal (stdMaxwellian 3 vs) * ∫⁻ w : Vel 3 × S,
          ENNReal.ofReal (grazingWeight K γ ε η vs w) * ENNReal.ofReal (g w.1 ^ 2)
            ∂(volume.prod (sphereMeasure 3)) := by
          refine lintegral_congr fun vs => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun w => ?_
          simp only
          rw [ENNReal.ofReal_mul (stdMaxwellian_pos vs).le]
          ring
      _ ≤ ∫⁻ vs, ENNReal.ofReal (stdMaxwellian 3 vs) *
          (T * ∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2)) :=
          lintegral_mono fun vs => mul_le_mul_right (lintegral_grazingWeight_loss_le h hη hg vs) _
      _ = T * ∫⁻ vs, ENNReal.ofReal (stdMaxwellian 3 vs) *
          ∫⁻ v, ENNReal.ofReal (‖v - vs‖ ^ γ * g v ^ 2) := by
          rw [← lintegral_const_mul' _ _ (by finiteness)]
          exact lintegral_congr fun vs => by ring
      _ ≤ _ := mul_le_mul_right (lintegral_stdMaxwellian_mul_le hconv hg) _
  -- the bound at every cutoff
  have hcut (η : ℝ) (hη : 0 < η) :
      collisionDifferenceEnergyWith (J.angularTruncation η) (stdMaxwellian 3) fp +
          collisionDifferenceEnergyWith (J.angularTruncation η) (stdMaxwellian 3) fn ≤
        2 * particleDirichletForm J f + ENNReal.ofReal c * (Cμ * weightedVelocityEnergy γ f) := by
    have hJηb := J.measurable_angularTruncation_ang hJb η
    have red := collisionDifferenceEnergyWith_posPart_negPart_add_le (J.angularTruncation η)
      hJkm hJηb hf
    have g1 := hgain η hη hfp hWp
    have g2 := hgain η hη hfn hWn
    have hLfin : maxwellLossEnergy (J.angularTruncation η) fp +
        maxwellLossEnergy (J.angularTruncation η) fn ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hloss η hη hfp hWp, hloss η hη hfn hWn⟩
    have hP : particleDirichletForm (J.angularTruncation η) f ≤ particleDirichletForm J f := by
      unfold particleDirichletForm
      exact mul_le_mul_right (lintegral_mono' (collisionMeasure_angularTruncation_le J η) le_rfl) _
    refine ENNReal.le_of_add_le_add_right hLfin (red.trans ?_)
    calc 2 * particleDirichletForm (J.angularTruncation η) f +
          (maxwellGainEnergy (J.angularTruncation η) fp +
            maxwellGainEnergy (J.angularTruncation η) fn)
        ≤ 2 * particleDirichletForm J f +
          ((maxwellLossEnergy (J.angularTruncation η) fp +
              ENNReal.ofReal c * (Cμ * weightedVelocityEnergy γ fp)) +
            (maxwellLossEnergy (J.angularTruncation η) fn +
              ENNReal.ofReal c * (Cμ * weightedVelocityEnergy γ fn))) := by gcongr
      _ = _ := by rw [← hWsplit]; ring
  -- remove the cutoff
  let F (p : P × P) : ℝ≥0∞ :=
    ENNReal.ofReal (stdMaxwellian 3 p.1.2 * (fp p.2.1 - fp p.1.1) ^ 2) +
      ENNReal.ofReal (stdMaxwellian 3 p.1.2 * (fn p.2.1 - fn p.1.1) ^ 2)
  have hF : Measurable F := by fun_prop
  have hFeq (L : CollisionKernel 3) : ∫⁻ x, F (collisionPair x) ∂L.collisionMeasure =
      collisionDifferenceEnergyWith L (stdMaxwellian 3) fp +
        collisionDifferenceEnergyWith L (stdMaxwellian 3) fn := by
    unfold collisionDifferenceEnergyWith
    simp only [F, collisionPair]
    rw [lintegral_add_left (by fun_prop)]
  have hfinal : ENNReal.ofReal c * (Cμ * weightedVelocityEnergy γ f) =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1) * 8) * Cμ * grazingMoment K ε *
        weightedVelocityEnergy γ f := by rw [hc_eq]; ring
  rw [← hfinal, ← hFeq J]
  refine lintegral_collisionPair_le_of_angularTruncation_le J hJkm hJb hF
    (fun p => by simp [F]) fun η hη => ?_
  rw [hFeq]
  exact hcut η hη

end KineticTheory.Boltzmann.AMSY

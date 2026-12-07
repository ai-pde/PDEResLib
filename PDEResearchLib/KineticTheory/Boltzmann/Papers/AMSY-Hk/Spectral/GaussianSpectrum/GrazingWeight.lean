import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.GrazingCancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.PositiveNegativeParts

/-!
# The kinetic factor and the velocity weight in the grazing energy (Prop 4.1, technique of [9])

AMSY, proof of Proposition 4.1: "using the technique of proof of [9, Proposition 2.1]" the energy
`∫ |v - v⋆|^γ b₂ µ⋆ (g′ - g)²` controls the Fourier energy of `⟨v⟩^{γ/2} g`. The technique (AMUXY
JFA (2012) §2; Kyoto (2012), Proposition 2.1) bounds the kinetic factor from below by the weight
at the post-collisional velocity, `|v - v⋆|^γ ≳ ⟨v′⟩^γ ⟨v⋆⟩^{-γ}`, and commutes the weight
`W = ⟨v⟩^{γ/2}` through the difference:

  `W′² (g′ - g)² ≥ ½ ((W g)′ - W g)² - (W′ - W)² g²`,  `(W′ - W)² ≲ ⟨v⟩^γ ⟨v⋆⟩² sin²(θ/2)`.

The kinetic lower bound fails near `v = v⋆`. Kyoto removes that region with a partition of unity
in `v` and commutators `[⟨D⟩^s, φ]`. Here it is removed by cutting the relative velocities
`|v - v⋆| < r`: the removed part is translation invariant in `v`, hence a Fourier multiplier
(Plancherel for translation differences), and its symbol is `≲ r^{3+2s} |ξ|^{2s}`, small with `r`.
This replaces the partition of unity and gives the same conclusion (see the design note).

## Main results

* `sq_bracket_rpow_postVel_sub_le`: the commutator `(W′ - W)² ≤ 2 ⟨v⟩^γ ⟨v⋆⟩² sin²(θ/2)`.
* `collisionDifferenceEnergyWith_weight_le`: the kinetic/weight step,
  `½ N_{narrow}(W g) ≤ κ⁻¹ N_Φ(g) + Comm(g) + ½ R_r(W g)`.
* `commutatorEnergy_le`, `diagonalEnergy_le`: the bounds of the two error terms.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff KineticTheory.AveragingLemma

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1
/-- The unit sphere centered at the origin of `Vel 3`. -/
local notation "S" => sphere (0 : Vel 3) 1

/-! ### The weight commutator -/

/-- Concavity of `t ↦ t^α`, `0 ≤ α ≤ 1`: `x^α - y^α ≤ α y^{α-1} (x - y)` for `0 < y ≤ x`. -/
private theorem rpow_sub_rpow_le {α x y : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (hy : 0 < y)
    (hxy : y ≤ x) : x ^ α - y ^ α ≤ α * y ^ (α - 1) * (x - y) := by
  have hs : -1 ≤ (x - y) / y := by
    rw [le_div_iff₀ hy]; linarith
  have h := rpow_one_add_le_one_add_mul_self hs hα hα'
  have hx : x = y * (1 + (x - y) / y) := by field_simp; ring
  calc x ^ α - y ^ α = y ^ α * (1 + (x - y) / y) ^ α - y ^ α := by
        rw [hx, Real.mul_rpow hy.le (by linarith)]
        congr 2
        field_simp; ring
    _ ≤ y ^ α * (1 + α * ((x - y) / y)) - y ^ α :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hy.le _)) _
    _ = α * (y ^ α / y) * (x - y) := by field_simp; ring
    _ = α * y ^ (α - 1) * (x - y) := by rw [Real.rpow_sub_one hy.ne']

/-- `(⟨a⟩^α - ⟨b⟩^α)² ≤ α² min(⟨a⟩, ⟨b⟩)^{2α-2} |a - b|²` for `0 ≤ α ≤ 1`. -/
private theorem sq_bracket_rpow_sub_le {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (a b : Vel 3) :
    (bracket a ^ α - bracket b ^ α) ^ 2 ≤
      α ^ 2 * min (bracket a) (bracket b) ^ (2 * α - 2) * ‖a - b‖ ^ 2 := by
  have hab : |bracket a - bracket b| ≤ ‖a - b‖ := by
    rw [abs_le]
    constructor
    · linarith [bracket_le_add_norm_sub b a, norm_sub_rev a b]
    · linarith [bracket_le_add_norm_sub a b]
  set m := min (bracket a) (bracket b)
  have hm : 0 < m := lt_min (bracket_pos a) (bracket_pos b)
  have hpow : m ^ (2 * α - 2) = (m ^ (α - 1)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; ring_nf
  have key : |bracket a ^ α - bracket b ^ α| ≤ α * m ^ (α - 1) * |bracket a - bracket b| := by
    rcases le_total (bracket b) (bracket a) with h | h
    · have hm' : m = bracket b := min_eq_right h
      rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (bracket_pos b).le h hα)),
        abs_of_nonneg (sub_nonneg.2 h), hm']
      exact rpow_sub_rpow_le hα hα' (bracket_pos b) h
    · have hm' : m = bracket a := min_eq_left h
      rw [abs_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow (bracket_pos a).le h hα)),
        abs_of_nonpos (sub_nonpos.2 h), hm', neg_sub, neg_sub]
      exact rpow_sub_rpow_le hα hα' (bracket_pos a) h
  have hc : 0 ≤ α * m ^ (α - 1) := mul_nonneg hα (Real.rpow_nonneg hm.le _)
  calc (bracket a ^ α - bracket b ^ α) ^ 2 = |bracket a ^ α - bracket b ^ α| ^ 2 := (sq_abs _).symm
    _ ≤ (α * m ^ (α - 1) * ‖a - b‖) ^ 2 := by
        gcongr
        exact key.trans (mul_le_mul_of_nonneg_left hab hc)
    _ = _ := by rw [hpow]; ring

/-- **The weight commutator** (Kyoto (2012), proof of Proposition 2.1; AMUXY JFA (2012), §2.3): for
`W = ⟨·⟩^{γ/2}`, `0 ≤ γ ≤ 1`, and a forward direction `⟪v - v⋆, σ⟫ ≥ 0`,
`(W(v′) - W(v))² ≤ 4 ⟨v⟩^γ ⟨v⋆⟩² |v′ - v|²/|v - v⋆|²`. -/
theorem sq_bracket_rpow_postVel_sub_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) {v vs σ : Vel 3}
    (hσ : ‖σ‖ = 1) (hf : 0 ≤ ⟪v - vs, σ⟫) :
    (bracket (postVel v vs σ) ^ (γ / 2) - bracket v ^ (γ / 2)) ^ 2 * ‖v - vs‖ ^ 2 ≤
      4 * bracket v ^ γ * bracket vs ^ 2 * ‖postVel v vs σ - v‖ ^ 2 := by
  set v' := postVel v vs σ
  set m := min (bracket v') (bracket v)
  have hm : 0 < m := lt_min (bracket_pos _) (bracket_pos _)
  have h1 := sq_bracket_rpow_sub_le (α := γ / 2) (by linarith) (by linarith) v' v
  -- `|v - v⋆| ≤ 4 m ⟨v⋆⟩`
  have hu1 : ‖v - vs‖ ≤ 4 * bracket v * bracket vs := by
    have := norm_sub_le v vs
    nlinarith [norm_le_bracket v, norm_le_bracket vs, one_le_bracket v, one_le_bracket vs]
  have hu2 : ‖v - vs‖ ≤ 4 * bracket v' * bracket vs := by
    have hh := half_norm_le_norm_postVel_zero (u := v - vs) hσ hf
    rw [← postVel_sub] at hh
    have := norm_sub_le v' vs
    nlinarith [norm_le_bracket v', norm_le_bracket vs, one_le_bracket v', one_le_bracket vs]
  have hu : ‖v - vs‖ ≤ 4 * m * bracket vs := by
    rcases min_choice (bracket v') (bracket v) with h | h <;> simp only [m, h] <;> assumption
  have hmγ : m ^ (2 * (γ / 2) - 2) * ‖v - vs‖ ^ 2 ≤ 16 * m ^ γ * bracket vs ^ 2 := by
    have hpow : m ^ (2 * (γ / 2) - 2) * m ^ 2 = m ^ γ := by
      rw [← Real.rpow_natCast m 2, ← Real.rpow_add hm]; congr 1; push_cast; ring
    calc m ^ (2 * (γ / 2) - 2) * ‖v - vs‖ ^ 2 ≤ m ^ (2 * (γ / 2) - 2) * (4 * m * bracket vs) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
            (Real.rpow_nonneg hm.le _)
      _ = 16 * (m ^ (2 * (γ / 2) - 2) * m ^ 2) * bracket vs ^ 2 := by ring
      _ = 16 * m ^ γ * bracket vs ^ 2 := by rw [hpow]
  have hmv : m ^ γ ≤ bracket v ^ γ := Real.rpow_le_rpow hm.le (min_le_right _ _) hγ
  have hγ2 : (γ / 2) ^ 2 * 16 ≤ 4 := by nlinarith
  calc (bracket v' ^ (γ / 2) - bracket v ^ (γ / 2)) ^ 2 * ‖v - vs‖ ^ 2
      ≤ (γ / 2) ^ 2 * m ^ (2 * (γ / 2) - 2) * ‖v' - v‖ ^ 2 * ‖v - vs‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = (γ / 2) ^ 2 * (m ^ (2 * (γ / 2) - 2) * ‖v - vs‖ ^ 2) * ‖v' - v‖ ^ 2 := by ring
    _ ≤ (γ / 2) ^ 2 * (16 * m ^ γ * bracket vs ^ 2) * ‖v' - v‖ ^ 2 := by gcongr
    _ ≤ 4 * bracket v ^ γ * bracket vs ^ 2 * ‖v' - v‖ ^ 2 := by
        have := mul_le_mul hγ2 hmv (Real.rpow_nonneg hm.le _) (by norm_num)
        have hX : 0 ≤ bracket vs ^ 2 * ‖v' - v‖ ^ 2 := by positivity
        calc (γ / 2) ^ 2 * (16 * m ^ γ * bracket vs ^ 2) * ‖v' - v‖ ^ 2 =
              ((γ / 2) ^ 2 * 16 * m ^ γ) * (bracket vs ^ 2 * ‖v' - v‖ ^ 2) := by ring
          _ ≤ (4 * bracket v ^ γ) * (bracket vs ^ 2 * ‖v' - v‖ ^ 2) :=
              mul_le_mul_of_nonneg_right this hX
          _ = _ := by ring

/-! ### The kinetic factor -/

/-- Assume `0 ≤ a`, `0 ≤ b`, `0 ≤ p`, and `p ≤ 1`. Then `(a + b) ^ p` is bounded above by `a ^ p +
b ^ p`. -/
private theorem real_rpow_add_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  have h := NNReal.rpow_add_le_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp hp1
  exact_mod_cast h

/-- `⟨x⟩^γ e^{-|x|²/4} ≤ 2` for `0 ≤ γ ≤ 1`. -/
private theorem bracket_rpow_mul_exp_le {γ : ℝ} (hγ' : γ ≤ 1) (x : Vel 3) :
    bracket x ^ γ * Real.exp (-(‖x‖ ^ 2 / 4)) ≤ 2 := by
  have h1 : bracket x ^ γ ≤ 1 + ‖x‖ :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket x) hγ').trans
    ((Real.rpow_one _).le.trans (bracket_le_one_add x))
  have h2 : 1 + ‖x‖ ≤ 2 * Real.exp (‖x‖ ^ 2 / 4) := by
    have := Real.add_one_le_exp (‖x‖ ^ 2 / 4)
    nlinarith [sq_nonneg (‖x‖ - 1)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- **The kinetic lower bound away from the diagonal**: for `|v - v⋆| ≥ r`, `0 < r ≤ 1`,
`e^{-3|v⋆|²/4} ⟨v′⟩^γ ≤ κ_r⁻¹ |v - v⋆|^γ µ(v⋆)` with `κ_r = r^γ (2π)^{-3/2}/4`. -/
theorem narrowGaussian_mul_bracket_rpow_le {γ r : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hr : 0 < r)
    (hr1 : r ≤ 1) {v vs σ : Vel 3} (hσ : ‖σ‖ = 1) (hu : r ≤ ‖v - vs‖) :
    r ^ γ * (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) / 4 *
        (narrowGaussian vs * bracket (postVel v vs σ) ^ γ) ≤
      ‖v - vs‖ ^ γ * stdMaxwellian 3 vs := by
  set u := ‖v - vs‖
  have hu0 : 0 < u := hr.trans_le hu
  have hb := one_le_bracket vs
  -- `⟨v′⟩^γ ≤ 2 r^{-γ} ⟨v⋆⟩^γ |u|^γ`
  have hv' : bracket (postVel v vs σ) ≤ bracket vs + u := by
    have h := bracket_le_add_norm_sub (postVel v vs σ) vs
    have h' : ‖postVel v vs σ - vs‖ ≤ u := by
      rw [postVel_sub]; exact norm_postVel_zero_le hσ
    linarith
  have hpow : bracket (postVel v vs σ) ^ γ ≤ bracket vs ^ γ + u ^ γ :=
    (Real.rpow_le_rpow (bracket_pos _).le hv' hγ).trans
      (real_rpow_add_le (by linarith) hu0.le hγ hγ')
  have hrγ : r ^ γ ≤ u ^ γ := Real.rpow_le_rpow hr.le hu hγ
  have hr1γ : r ^ γ ≤ 1 := Real.rpow_le_one hr.le hr1 hγ
  have hbγ : 1 ≤ bracket vs ^ γ := Real.one_le_rpow hb hγ
  have hk : r ^ γ * bracket (postVel v vs σ) ^ γ ≤ 2 * bracket vs ^ γ * u ^ γ := by
    nlinarith [Real.rpow_nonneg hr.le γ, Real.rpow_nonneg hu0.le γ]
  -- the Gaussian factors
  have hμ : stdMaxwellian 3 vs = (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) *
      (narrowGaussian vs * Real.exp (‖vs‖ ^ 2 / 4)) := by
    rw [stdMaxwellian_def, narrowGaussian, ← Real.exp_add]
    congr 2
    ring
  have he := bracket_rpow_mul_exp_le hγ' vs
  have hn : 0 ≤ narrowGaussian vs := narrowGaussian_nonneg vs
  have hc : 0 ≤ (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) := by positivity
  have hE : 0 < Real.exp (‖vs‖ ^ 2 / 4) := Real.exp_pos _
  have he' : bracket vs ^ γ ≤ 2 * Real.exp (‖vs‖ ^ 2 / 4) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at he
    have : Real.exp (-(‖vs‖ ^ 2 / 4)) * Real.exp (‖vs‖ ^ 2 / 4) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (‖vs‖ ^ 2 / 4)]
  rw [hμ]
  have hA : 0 ≤ (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) * narrowGaussian vs := mul_nonneg hc hn
  calc r ^ γ * (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) / 4 *
        (narrowGaussian vs * bracket (postVel v vs σ) ^ γ)
      = ((2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) * narrowGaussian vs) / 4 *
          (r ^ γ * bracket (postVel v vs σ) ^ γ) := by ring
    _ ≤ ((2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) * narrowGaussian vs) / 4 *
          (2 * bracket vs ^ γ * u ^ γ) := by gcongr
    _ ≤ ((2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) * narrowGaussian vs) / 4 *
          (2 * (2 * Real.exp (‖vs‖ ^ 2 / 4)) * u ^ γ) := by
        gcongr
    _ = u ^ γ * ((2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) *
          (narrowGaussian vs * Real.exp (‖vs‖ ^ 2 / 4))) := by ring

/-! ### The kinetic/weight step -/

/-- The commutator energy `∫ b₂ e^{-3|v⋆|²/4} (W(v′) - W(v))² g(v)²`, `W = ⟨·⟩^{γ/2}`. -/
def grazingCommutatorEnergy (K : CollisionKernel 3) (ε γ : ℝ) (g : Vel 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (narrowGaussian x.1.2 *
    (bracket (postVel x.1.1 x.1.2 x.2) ^ (γ / 2) - bracket x.1.1 ^ (γ / 2)) ^ 2 * g x.1.1 ^ 2)
      ∂(maxwellGrazingKernel K ε).collisionMeasure

/-- The near-diagonal energy `∫_{|v - v⋆| < r} b₂ (G(v′) - G(v))²`. -/
def grazingDiagonalEnergy (K : CollisionKernel 3) (ε r : ℝ) (G : Vel 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, {x : Z | ‖x.1.1 - x.1.2‖ < r}.indicator
    (fun x => ENNReal.ofReal ((G (postVel x.1.1 x.1.2 x.2) - G x.1.1) ^ 2)) x
      ∂(maxwellGrazingKernel K ε).collisionMeasure

/-- **The kinetic factor and the weight** (AMSY, proof of Prop 4.1, technique of [9]): with
`G = ⟨v⟩^{γ/2} g` and `κ_r = r^γ (2π)^{-3/2}/4`,
`N_{narrow}(G) ≤ (2/κ_r) N_Φ(g) + 2 Comm(g) + R_r(G)`, where `N_Φ` is the energy with kinetic
factor `|u|^γ` and the Maxwellian background, and `N_{narrow}` the Maxwell-molecule energy with the
background `e^{-3|v⋆|²/4}`. -/
theorem collisionDifferenceEnergyWith_weight_le {K J : CollisionKernel 3} {γ ε r : ℝ}
    (hb0 : Measurable K.ang) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hJk : ∀ t ≥ 0, J.kin t = t ^ γ)
    (hJa : J.ang = (grazingKernel K ε).ang) (hJkm : Measurable J.kin) (hr : 0 < r)
    (hr1 : r ≤ 1) {g : Vel 3 → ℝ} (hg : Measurable g) :
    collisionDifferenceEnergyWith (maxwellGrazingKernel K ε) narrowGaussian
        (fun v => bracket v ^ (γ / 2) * g v) ≤
      ENNReal.ofReal (2 / (r ^ γ * (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) / 4)) *
          collisionDifferenceEnergyWith J (stdMaxwellian 3) g +
        2 * grazingCommutatorEnergy K ε γ g +
        grazingDiagonalEnergy K ε r (fun v => bracket v ^ (γ / 2) * g v) := by
  set κ := r ^ γ * (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) / 4
  have hκ : 0 < κ := by positivity
  set K₀ := maxwellGrazingKernel K ε
  have hK₀k : Measurable K₀.kin := measurable_const
  have hJb : Measurable J.ang := hJa ▸ measurable_grazingKernel_ang ε hb0
  have hμm : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hbr : Measurable (bracket : Vel 3 → ℝ) := continuous_bracket.measurable
  have hnm := measurable_narrowGaussian
  -- the energy with the kinetic factor, against the Maxwell-molecule measure
  have hΦ : collisionDifferenceEnergyWith J (stdMaxwellian 3) g =
      ∫⁻ x, ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) * ENNReal.ofReal (stdMaxwellian 3 x.1.2 *
        (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ∂K₀.collisionMeasure := by
    unfold collisionDifferenceEnergyWith
    exact lintegral_collisionMeasure_eq_of_kinetic_mul hJkm hK₀k hJb hJa.symm
      (ρ := fun t => t ^ γ) (by fun_prop) (fun t ht => by rw [hJk t ht]; simp [K₀,
        maxwellGrazingKernel]) (by fun_prop)
  have hm1 : Measurable fun x : Z => ENNReal.ofReal (2 / κ) *
      (ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) * ENNReal.ofReal (stdMaxwellian 3 x.1.2 *
        (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)) := by fun_prop
  have hm2 : Measurable fun x : Z => 2 * ENNReal.ofReal (narrowGaussian x.1.2 *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ (γ / 2) - bracket x.1.1 ^ (γ / 2)) ^ 2 *
        g x.1.1 ^ 2) := by fun_prop
  have hm1' : Measurable fun x : Z => ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) *
      ENNReal.ofReal (stdMaxwellian 3 x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) := by
    fun_prop
  have hm2' : Measurable fun x : Z => ENNReal.ofReal (narrowGaussian x.1.2 *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ (γ / 2) - bracket x.1.1 ^ (γ / 2)) ^ 2 *
        g x.1.1 ^ 2) := by fun_prop
  have hm3 : Measurable fun x : Z => {x : Z | ‖x.1.1 - x.1.2‖ < r}.indicator
      (fun x => ENNReal.ofReal (((fun v => bracket v ^ (γ / 2) * g v) (postVel x.1.1 x.1.2 x.2) -
        (fun v => bracket v ^ (γ / 2) * g v) x.1.1) ^ 2)) x :=
    Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)
  have hsum : ∫⁻ x, (ENNReal.ofReal (2 / κ) *
        (ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) * ENNReal.ofReal (stdMaxwellian 3 x.1.2 *
          (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)) +
      2 * ENNReal.ofReal (narrowGaussian x.1.2 *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ (γ / 2) - bracket x.1.1 ^ (γ / 2)) ^ 2 *
          g x.1.1 ^ 2) +
      {x : Z | ‖x.1.1 - x.1.2‖ < r}.indicator
        (fun x => ENNReal.ofReal (((fun v => bracket v ^ (γ / 2) * g v) (postVel x.1.1 x.1.2 x.2)
          - (fun v => bracket v ^ (γ / 2) * g v) x.1.1) ^ 2)) x) ∂K₀.collisionMeasure =
      ENNReal.ofReal (2 / κ) * (∫⁻ x, ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) *
          ENNReal.ofReal (stdMaxwellian 3 x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
            ∂K₀.collisionMeasure) +
        2 * grazingCommutatorEnergy K ε γ g +
        grazingDiagonalEnergy K ε r (fun v => bracket v ^ (γ / 2) * g v) := by
    have hm12 : Measurable fun x : Z => ENNReal.ofReal (2 / κ) *
        (ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ) * ENNReal.ofReal (stdMaxwellian 3 x.1.2 *
          (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)) +
        2 * ENNReal.ofReal (narrowGaussian x.1.2 *
          (bracket (postVel x.1.1 x.1.2 x.2) ^ (γ / 2) - bracket x.1.1 ^ (γ / 2)) ^ 2 *
            g x.1.1 ^ 2) := hm1.add hm2
    rw [lintegral_add_left hm12, lintegral_add_left hm1, lintegral_const_mul _ hm1',
      lintegral_const_mul _ hm2']
    rfl
  rw [hΦ, ← hsum]
  unfold collisionDifferenceEnergyWith
  refine lintegral_mono fun x => ?_
  -- the pointwise inequality
  set v := x.1.1
  set vs := x.1.2
  set v' := postVel x.1.1 x.1.2 x.2
  have hσ : ‖(x.2 : Vel 3)‖ = 1 := norm_eq_of_mem_sphere x.2
  set w := bracket v ^ (γ / 2)
  set w' := bracket v' ^ (γ / 2)
  set a := g v
  set a' := g v'
  have hn0 : 0 ≤ narrowGaussian vs := narrowGaussian_nonneg vs
  have hn1 : narrowGaussian vs ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hsq : (w' * a' - w * a) ^ 2 ≤ 2 * w' ^ 2 * (a' - a) ^ 2 + 2 * (w' - w) ^ 2 * a ^ 2 := by
    nlinarith [sq_nonneg (w' * (a' - a) - (w' - w) * a)]
  have hw' : w' ^ 2 = bracket v' ^ γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos _).le]; norm_num
  by_cases hu : r ≤ ‖v - vs‖
  · rw [indicator_of_notMem (show x ∉ {x : Z | ‖x.1.1 - x.1.2‖ < r} from not_lt.2 hu), add_zero]
    have hk := narrowGaussian_mul_bracket_rpow_le hγ hγ' hr hr1 hσ hu
    have hμ0 : 0 ≤ stdMaxwellian 3 vs := (stdMaxwellian_pos vs).le
    have hU0 : 0 ≤ ‖v - vs‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    have h1 : narrowGaussian vs * w' ^ 2 ≤ ‖v - vs‖ ^ γ * stdMaxwellian 3 vs / κ := by
      rw [hw', le_div_iff₀ hκ]
      calc narrowGaussian vs * bracket v' ^ γ * κ = κ * (narrowGaussian vs * bracket v' ^ γ) := by
            ring
        _ ≤ _ := hk
    have hmain : narrowGaussian vs * (w' * a' - w * a) ^ 2 ≤
        2 / κ * (‖v - vs‖ ^ γ * (stdMaxwellian 3 vs * (a' - a) ^ 2)) +
          2 * (narrowGaussian vs * (w' - w) ^ 2 * a ^ 2) := by
      calc narrowGaussian vs * (w' * a' - w * a) ^ 2 ≤
            narrowGaussian vs * (2 * w' ^ 2 * (a' - a) ^ 2 + 2 * (w' - w) ^ 2 * a ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hn0
        _ = 2 * (narrowGaussian vs * w' ^ 2) * (a' - a) ^ 2 +
            2 * (narrowGaussian vs * (w' - w) ^ 2 * a ^ 2) := by ring
        _ ≤ 2 * (‖v - vs‖ ^ γ * stdMaxwellian 3 vs / κ) * (a' - a) ^ 2 +
            2 * (narrowGaussian vs * (w' - w) ^ 2 * a ^ 2) := by gcongr
        _ = _ := by field_simp
    have hA : 0 ≤ 2 / κ * (‖v - vs‖ ^ γ * (stdMaxwellian 3 vs * (a' - a) ^ 2)) :=
      mul_nonneg (by positivity) (mul_nonneg hU0 (mul_nonneg hμ0 (sq_nonneg _)))
    have hB : 0 ≤ narrowGaussian vs * (w' - w) ^ 2 * a ^ 2 :=
      mul_nonneg (mul_nonneg hn0 (sq_nonneg _)) (sq_nonneg _)
    calc ENNReal.ofReal (narrowGaussian vs * (w' * a' - w * a) ^ 2)
        ≤ ENNReal.ofReal (2 / κ * (‖v - vs‖ ^ γ * (stdMaxwellian 3 vs * (a' - a) ^ 2)) +
            2 * (narrowGaussian vs * (w' - w) ^ 2 * a ^ 2)) := ENNReal.ofReal_le_ofReal hmain
      _ = _ := by
          rw [ENNReal.ofReal_add hA (mul_nonneg zero_le_two hB)]
          congr 1
          · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hU0]
          · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · rw [indicator_of_mem (show x ∈ {x : Z | ‖x.1.1 - x.1.2‖ < r} from not_le.1 hu)]
    refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_of_le_one_left (sq_nonneg _) hn1)

/-! ### The commutator energy -/

/-- The angular integral of `b₂ sin²(θ/2)` in any direction is `|S¹| ‖θ² b₂‖`. -/
theorem lintegral_sphere_grazing_le {K : CollisionKernel 3} (hb0 : Measurable K.ang) {ε : ℝ}
    {e : Vel 3} (he : ‖e‖ = 1) :
    ∫⁻ σ : S, ENNReal.ofReal ((grazingKernel K ε).ang ⟪e, (σ : Vel 3)⟫) *
        ENNReal.ofReal ((1 - ⟪e, (σ : Vel 3)⟫) / 2) ∂sphereMeasure 3 ≤
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * grazingMoment K ε := by
  have hF : Measurable fun t : ℝ => ENNReal.ofReal ((grazingKernel K ε).ang t) *
      ENNReal.ofReal ((1 - t) / 2) :=
    (measurable_grazingKernel_ang ε hb0).ennreal_ofReal.mul (by fun_prop)
  have h := PDEResLib.lintegral_toSphere_comp_inner (E := Vel 3) (by simp) he hF
  rw [finrank_euclideanSpace_fin] at h
  change ∫⁻ σ : S, _ ∂(volume : Measure (Vel 3)).toSphere ≤ _
  rw [h]
  refine mul_le_mul_right ?_ _
  unfold grazingMoment
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun θ => ?_
  by_cases hθ : θ ∈ Ioo 0 Real.pi
  · rw [indicator_of_mem hθ, show (3 : ℕ) - 2 = 1 from rfl, pow_one,
      grazingKernel_ang_cos ⟨hθ.1.le, hθ.2.le⟩]
    split_ifs with hεθ
    · simp
    · rw [indicator_of_mem (show θ ∈ Ioc 0 ε from ⟨hθ.1, not_lt.1 hεθ⟩),
        ENNReal.ofReal_mul (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)]
      exact le_of_eq (by ring)
  · rw [indicator_of_notMem hθ]; exact zero_le

/-- `C_n = ∫ e^{-3|v|²/4} ⟨v⟩² dv < ∞`. -/
theorem lintegral_narrowGaussian_mul_bracket_sq_ne_top :
    ∫⁻ v : Vel 3, ENNReal.ofReal (narrowGaussian v * bracket v ^ 2) ≠ ⊤ := by
  obtain ⟨C, hC, hb⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le (E := Vel 3)
    0 2 0 (by simp) (ρ := 3 / 4) (by norm_num)
  refine ne_top_of_le_ne_top (by finiteness : C * ENNReal.ofReal (bracket (0 : Vel 3) ^ (0 + 2 : ℝ))
    ≠ ⊤) ((le_of_eq (lintegral_congr fun v => ?_)).trans (hb 0))
  congr 1
  simp only [narrowGaussian, Real.rpow_zero, one_mul, mul_one, add_zero]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- **The commutator energy** is bounded by the second angular moment:
`Comm(g) ≤ 4 |S¹| ‖θ² b₂‖ C_n ∫ ⟨v⟩^γ g²`. -/
theorem grazingCommutatorEnergy_le {K : CollisionKernel 3} (hb0 : Measurable K.ang) {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hεπ : ε ≤ Real.pi / 2) {g : Vel 3 → ℝ} (hg : Measurable g) :
    grazingCommutatorEnergy K ε γ g ≤
      ENNReal.ofReal (4 * UnitSphereArea.unitSphereArea (3 - 1)) * grazingMoment K ε *
        (∫⁻ v : Vel 3, ENNReal.ofReal (narrowGaussian v * bracket v ^ 2)) *
          weightedVelocityEnergy γ g := by
  set K₀ := maxwellGrazingKernel K ε
  have hK₀f : IsForwardSupported K₀ := isForwardSupported_maxwellGrazingKernel K hεπ
  have hb₂ : Measurable (grazingKernel K ε).ang := measurable_grazingKernel_ang ε hb0
  have hbr : Measurable (bracket : Vel 3 → ℝ) := continuous_bracket.measurable
  have hnm := measurable_narrowGaussian
  let D (x : Z) : ℝ≥0∞ := ENNReal.ofReal (K₀.B (x.1.1 - x.1.2) x.2)
  have hD : Measurable D := (K₀.measurable_B_comp measurable_const hb₂ (by fun_prop)
    (by fun_prop)).ennreal_ofReal
  let F (x : Z) : ℝ≥0∞ := ENNReal.ofReal (narrowGaussian x.1.2 *
    (bracket (postVel x.1.1 x.1.2 x.2) ^ (γ / 2) - bracket x.1.1 ^ (γ / 2)) ^ 2 * g x.1.1 ^ 2)
  have hF : Measurable F := by fun_prop
  let A (x : Z) : ℝ≥0∞ := ENNReal.ofReal ((grazingKernel K ε).ang
      (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖)) *
    ENNReal.ofReal ((1 - ⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ / ‖x.1.1 - x.1.2‖) / 2)
  let V (p : Vel 3 × Vel 3) : ℝ≥0∞ := ENNReal.ofReal 4 *
    ENNReal.ofReal (narrowGaussian p.2 * bracket p.2 ^ 2) *
      ENNReal.ofReal (bracket p.1 ^ γ * g p.1 ^ 2)
  have hV : Measurable V := by
    have := (continuous_bracket_rpow (E := Vel 3) γ).measurable; fun_prop
  have hA : Measurable A :=
    (hb₂.comp (by fun_prop)).ennreal_ofReal.mul (by fun_prop)
  have hpt (x : Z) : D x * F x ≤ V x.1 * A x := by
    have hσ : ‖(x.2 : Vel 3)‖ = 1 := norm_eq_of_mem_sphere x.2
    set u := x.1.1 - x.1.2
    have hB : K₀.B u x.2 = (grazingKernel K ε).ang (⟪u, (x.2 : Vel 3)⟫ / ‖u‖) := by
      simp only [CollisionKernel.B, K₀, maxwellGrazingKernel, one_mul]
    by_cases hneg : ⟪u, (x.2 : Vel 3)⟫ < 0
    · have h0 : K₀.B u x.2 = 0 := by
        rw [CollisionKernel.B]
        rw [hK₀f.ang_div_norm_eq_zero_of_inner_neg hσ hneg, mul_zero]
      show ENNReal.ofReal (K₀.B u x.2) * F x ≤ _
      rw [h0, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
    push Not at hneg
    show ENNReal.ofReal (K₀.B u x.2) * F x ≤ V x.1 * A x
    rw [hB]
    rcases eq_or_ne u 0 with hu | hu
    · have hv : x.1.1 = x.1.2 := sub_eq_zero.1 hu
      have hp : postVel x.1.1 x.1.2 x.2 = x.1.1 := by
        simp only [postVel, hv, sub_self, norm_zero, zero_div, zero_smul, add_zero]
        module
      simp only [F, hp, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_mul, ENNReal.ofReal_zero]
      exact zero_le
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hcomm := sq_bracket_rpow_postVel_sub_le hγ hγ' hσ hneg
    have hdisp : ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2 =
        ‖u‖ ^ 2 * ((1 - ⟪u, (x.2 : Vel 3)⟫ / ‖u‖) / 2) := by
      rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq _ hσ]; ring
    rw [hdisp] at hcomm
    have hW : (bracket (postVel x.1.1 x.1.2 x.2) ^ (γ / 2) - bracket x.1.1 ^ (γ / 2)) ^ 2 ≤
        4 * bracket x.1.1 ^ γ * bracket x.1.2 ^ 2 * ((1 - ⟪u, (x.2 : Vel 3)⟫ / ‖u‖) / 2) := by
      have hu2 : 0 < ‖u‖ ^ 2 := by positivity
      nlinarith
    have hc0 : 0 ≤ (1 - ⟪u, (x.2 : Vel 3)⟫ / ‖u‖) / 2 := by
      linarith [one_sub_inner_div_norm_nonneg u hσ]
    have hb2 := (grazingKernel K ε).ang_nonneg (⟪u, (x.2 : Vel 3)⟫ / ‖u‖)
    have hn0 := narrowGaussian_nonneg x.1.2
    have hg2 := sq_nonneg (g x.1.1)
    have hbγ := bracket_rpow_nonneg x.1.1 γ
    have hN : 0 ≤ narrowGaussian x.1.2 * bracket x.1.2 ^ 2 := mul_nonneg hn0 (sq_nonneg _)
    have hWg : 0 ≤ bracket x.1.1 ^ γ * g x.1.1 ^ 2 := mul_nonneg hbγ hg2
    have hRHS : V x.1 * A x = ENNReal.ofReal (4 * (narrowGaussian x.1.2 * bracket x.1.2 ^ 2) *
        (bracket x.1.1 ^ γ * g x.1.1 ^ 2) * ((grazingKernel K ε).ang (⟪u, (x.2 : Vel 3)⟫ / ‖u‖) *
          ((1 - ⟪u, (x.2 : Vel 3)⟫ / ‖u‖) / 2))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hb2]
    rw [hRHS]
    simp only [F]
    rw [← ENNReal.ofReal_mul hb2]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hW (mul_nonneg hn0 hg2)
    calc (grazingKernel K ε).ang (⟪u, (x.2 : Vel 3)⟫ / ‖u‖) * (narrowGaussian x.1.2 *
          (bracket (postVel x.1.1 x.1.2 x.2) ^ (γ / 2) - bracket x.1.1 ^ (γ / 2)) ^ 2 *
            g x.1.1 ^ 2) = (grazingKernel K ε).ang (⟪u, (x.2 : Vel 3)⟫ / ‖u‖) *
          (narrowGaussian x.1.2 * g x.1.1 ^ 2 *
            (bracket (postVel x.1.1 x.1.2 x.2) ^ (γ / 2) - bracket x.1.1 ^ (γ / 2)) ^ 2) := by ring
      _ ≤ (grazingKernel K ε).ang (⟪u, (x.2 : Vel 3)⟫ / ‖u‖) * (narrowGaussian x.1.2 *
          g x.1.1 ^ 2 * (4 * bracket x.1.1 ^ γ * bracket x.1.2 ^ 2 *
            ((1 - ⟪u, (x.2 : Vel 3)⟫ / ‖u‖) / 2))) := mul_le_mul_of_nonneg_left this hb2
      _ = _ := by ring
  have hae : ∀ᵐ p : Vel 3 × Vel 3 ∂(volume.prod volume), p.1 ≠ p.2 := by
    have hset : MeasurableSet {p : Vel 3 × Vel 3 | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [Measure.ae_prod_iff_ae_ae hset]
    exact ae_of_all _ fun v => by
      filter_upwards [(volume : Measure (Vel 3)).ae_ne v] with w hw
      exact Ne.symm hw
  set M := ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1)) * grazingMoment K ε
  have hinner : ∀ᵐ p : Vel 3 × Vel 3 ∂(volume.prod volume),
      ∫⁻ σ : S, V p * A (p, σ) ∂sphereMeasure 3 ≤ V p * M := by
    filter_upwards [hae] with p hp
    rw [lintegral_const_mul (V p)
      (show Measurable fun σ : S => A (p, σ) from hA.comp (measurable_const.prodMk measurable_id))]
    refine mul_le_mul_right ?_ _
    have he : ‖‖p.1 - p.2‖⁻¹ • (p.1 - p.2)‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hp)
    simpa only [A, inner_div_norm_eq_inner_inv_smul] using
      lintegral_sphere_grazing_le hb0 he
  unfold grazingCommutatorEnergy
  change ∫⁻ x, F x ∂((volume.prod volume).prod (sphereMeasure 3)).withDensity D ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF]
  refine (lintegral_mono fun x => hpt x).trans ?_
  rw [lintegral_prod (fun x : Z => V x.1 * A x) ((hV.comp measurable_fst).mul hA).aemeasurable]
  refine (lintegral_mono_ae hinner).trans_eq ?_
  have hV' : V = fun p : Vel 3 × Vel 3 => ENNReal.ofReal (bracket p.1 ^ γ * g p.1 ^ 2) *
      (ENNReal.ofReal 4 * ENNReal.ofReal (narrowGaussian p.2 * bracket p.2 ^ 2)) := by
    funext p; simp only [V]; ring
  rw [lintegral_mul_const _ hV, hV']
  beta_reduce
  have hprod := lintegral_prod_mul (μ := (volume : Measure (Vel 3)))
    (ν := (volume : Measure (Vel 3)))
    (f := fun v => ENNReal.ofReal (bracket v ^ γ * g v ^ 2))
    (g := fun w => ENNReal.ofReal 4 * ENNReal.ofReal (narrowGaussian w * bracket w ^ 2))
    (by fun_prop) (by fun_prop)
  rw [hprod, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by norm_num)]
  unfold weightedVelocityEnergy
  simp only [M]
  ring

/-! ### The near-diagonal energy -/

/-- The angular symbol of the near-diagonal energy: for `u ≠ 0`,
`∫ b(⟪û, σ⟫) |e^{2πi⟪z, ξ⟫} - 1|² dσ ≤ 4 c_s C π^{2s} |ξ|^{2s} |u|^{2s}` with `z = (|u|σ - u)/2`. -/
private theorem lintegral_sphere_translationDiffSymbol_le {K : CollisionKernel 3} {s : ℝ}
    {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : s < 1) {u : Vel 3} (hu : u ≠ 0)
    (ξ : Vel 3) :
    ∫⁻ σ : S, ENNReal.ofReal (K.ang (⟪u, (σ : Vel 3)⟫ / ‖u‖)) *
        ‖translationDiffSymbol ((1 / 2 : ℝ) • (‖u‖ • (σ : Vel 3) - u)) ξ‖ₑ ^ 2 ∂sphereMeasure 3 ≤
      C * ENNReal.ofReal (4 * angularMomentConst 3 s * Real.pi ^ (2 * s) *
        (‖ξ‖ ^ (2 * s) * ‖u‖ ^ (2 * s))) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [translationDiffSymbol_zero_right, enorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, lintegral_const, zero_mul]
    exact zero_le
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hu
  set ρ : ℝ := (Real.pi * ‖ξ‖ * ‖u‖)⁻¹
  have hρ : 0 < ρ := by positivity
  set A : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖u‖ ^ 2
  have hA : 0 ≤ A := by positivity
  have hpt (σ : S) : ENNReal.ofReal (K.ang (⟪u, (σ : Vel 3)⟫ / ‖u‖)) *
      ‖translationDiffSymbol ((1 / 2 : ℝ) • (‖u‖ • (σ : Vel 3) - u)) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal A * ENNReal.ofReal (K.ang ⟪e, (σ : Vel 3)⟫ *
        min ((1 - ⟪e, (σ : Vel 3)⟫) / 2) (ρ ^ 2)) := by
    have hσ : ‖(σ : Vel 3)‖ = 1 := norm_eq_of_mem_sphere σ
    have hz : (1 / 2 : ℝ) • (‖u‖ • (σ : Vel 3) - u) = -postVelStar u 0 σ := by
      rw [postVelStar_zero]; module
    have hzn : ‖(1 / 2 : ℝ) • (‖u‖ • (σ : Vel 3) - u)‖ ^ 2 =
        ‖u‖ ^ 2 * ((1 - ⟪e, (σ : Vel 3)⟫) / 2) := by
      rw [hz, norm_neg, norm_postVelStar_zero_sq_eq _ hσ, inner_div_norm_eq_inner_inv_smul]
      ring
    have hk := K.ang_nonneg ⟪e, (σ : Vel 3)⟫
    have hsym := enorm_translationDiffSymbol_sq_le ((1 / 2 : ℝ) • (‖u‖ • (σ : Vel 3) - u)) ξ
    have hmin : ‖translationDiffSymbol ((1 / 2 : ℝ) • (‖u‖ • (σ : Vel 3) - u)) ξ‖ₑ ^ 2 ≤
        ENNReal.ofReal (A * min ((1 - ⟪e, (σ : Vel 3)⟫) / 2) (ρ ^ 2)) := by
      refine hsym.trans ?_
      have hm : A * min ((1 - ⟪e, (σ : Vel 3)⟫) / 2) (ρ ^ 2) =
          min (A * ((1 - ⟪e, (σ : Vel 3)⟫) / 2)) 4 := by
        rw [mul_min_of_nonneg _ _ hA]
        congr 1
        simp only [A, ρ]
        field_simp
      rw [hm]
      rcases min_cases (A * ((1 - ⟪e, (σ : Vel 3)⟫) / 2)) 4 with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
        refine min_le_of_right_le (le_of_eq ?_)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hzn]
        congr 1
        simp only [A]
        ring
      · rw [h1]
        exact min_le_of_left_le (by simp)
    rw [inner_div_norm_eq_inner_inv_smul]
    calc ENNReal.ofReal (K.ang ⟪e, (σ : Vel 3)⟫) *
          ‖translationDiffSymbol ((1 / 2 : ℝ) • (‖u‖ • (σ : Vel 3) - u)) ξ‖ₑ ^ 2
        ≤ ENNReal.ofReal (K.ang ⟪e, (σ : Vel 3)⟫) *
          ENNReal.ofReal (A * min ((1 - ⟪e, (σ : Vel 3)⟫) / 2) (ρ ^ 2)) :=
          mul_le_mul_right hmin _
      _ = _ := by
          rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hA]
          congr 1; ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (h.lintegral_sphere_min_le (by norm_num) hs he hρ) _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul hA]
  congr 2
  have hρ2 : ρ ^ (2 - 2 * s) = (Real.pi * ‖ξ‖ * ‖u‖) ^ (2 * s - 2) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; ring_nf
  rw [hρ2, Real.mul_rpow (by positivity) hu0.le, Real.mul_rpow (by positivity) hξ0.le]
  simp only [A]
  rw [Real.rpow_sub (by positivity), Real.rpow_sub hξ0, Real.rpow_sub hu0]
  norm_num
  field_simp

/-- **The near-diagonal energy is a small Fourier multiplier**: the relative velocities
`|v - v⋆| < r` contribute at most `C' r^{2s} ∫ |ξ|^{2s} |Ĝ|²` (Plancherel for translation
differences, after the change of variables `v⋆ = v - u`). -/
theorem grazingDiagonalEnergy_le {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs0 : 0 ≤ s) (hs : s < 1) {ε r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {G : Vel 3 → ℝ} (hGm : Measurable G) (hG : MemLp G 2 volume) :
    grazingDiagonalEnergy K ε r G ≤
      C * ENNReal.ofReal (4 * angularMomentConst 3 s * Real.pi ^ (2 * s) * r ^ (2 * s)) *
        volume (ball (0 : Vel 3) 1) *
          velocityFrequencyEnergy s ⇑(𝓕 (realL2 hG) : Lp ℂ 2 (volume : Measure (Vel 3))) := by
  have hb0 := h.measurable_ang
  set K₀ := maxwellGrazingKernel K ε
  have hb₂ : Measurable (grazingKernel K ε).ang := measurable_grazingKernel_ang ε hb0
  set Ĝ : Vel 3 → ℂ := ⇑(𝓕 (realL2 hG) : Lp ℂ 2 (volume : Measure (Vel 3)))
  set c : ℝ := 4 * angularMomentConst 3 s * Real.pi ^ (2 * s)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (angularMomentConst_nonneg hs))
    (by positivity)
  have hGc : MemLp (fun v => (G v : ℂ)) 2 volume := hG.ofReal
  have hĜm : Measurable fun ξ => ‖Ĝ ξ‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable _).measurable.enorm.pow_const 2
  have hpost (v u : Vel 3) (σ : S) :
      postVel v (v - u) σ = v + (1 / 2 : ℝ) • (‖u‖ • (σ : Vel 3) - u) := by
    simp only [postVel, sub_sub_cancel]; module
  -- the integrand in the variables `(v, u, σ)`, `v⋆ = v - u`
  let Φ (q : Vel 3 × S) : ℝ≥0∞ := if ‖q.1‖ < r then
    ENNReal.ofReal (K.ang (⟪q.1, (q.2 : Vel 3)⟫ / ‖q.1‖)) else 0
  let z (q : Vel 3 × S) : Vel 3 := (1 / 2 : ℝ) • (‖q.1‖ • (q.2 : Vel 3) - q.1)
  have hz : Measurable z := by unfold z; fun_prop
  have hΦm : Measurable Φ := by
    have h1 : Measurable fun q : Vel 3 × S =>
        ENNReal.ofReal (K.ang (⟪q.1, (q.2 : Vel 3)⟫ / ‖q.1‖)) :=
      (hb0.comp (by fun_prop)).ennreal_ofReal
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) h1 measurable_const
  let T (v : Vel 3) (q : Vel 3 × S) : ℝ≥0∞ := ‖(G (v + z q) : ℂ) - G v‖ₑ ^ 2
  have hTm : Measurable fun p : Vel 3 × (Vel 3 × S) => T p.1 p.2 := by
    unfold T; fun_prop
  -- Step A–C: the energy as an integral over `(v, u, σ)`
  have hstepA : grazingDiagonalEnergy K ε r G ≤ ∫⁻ v, ∫⁻ q : Vel 3 × S, Φ q * T v q
      ∂(volume.prod (sphereMeasure 3)) := by
    let Ψ (x : Z) : ℝ≥0∞ := ENNReal.ofReal (K.ang (⟪x.1.1 - x.1.2, (x.2 : Vel 3)⟫ /
      ‖x.1.1 - x.1.2‖)) * {x : Z | ‖x.1.1 - x.1.2‖ < r}.indicator
        (fun x => ENNReal.ofReal ((G (postVel x.1.1 x.1.2 x.2) - G x.1.1) ^ 2)) x
    have hΨ : Measurable Ψ := by
      refine (hb0.comp (by fun_prop)).ennreal_ofReal.mul ?_
      exact Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)
    have hD₀ : Measurable fun x : Z => ENNReal.ofReal (K₀.B (x.1.1 - x.1.2) x.2) :=
      (K₀.measurable_B_comp measurable_const hb₂ (by fun_prop) (by fun_prop)).ennreal_ofReal
    have h1 : grazingDiagonalEnergy K ε r G ≤
        ∫⁻ x, Ψ x ∂((volume.prod volume).prod (sphereMeasure 3)) := by
      unfold grazingDiagonalEnergy
      change ∫⁻ x, _ ∂((volume.prod volume).prod (sphereMeasure 3)).withDensity _ ≤ _
      rw [lintegral_withDensity_eq_lintegral_mul _ hD₀ (Measurable.indicator (by fun_prop)
        (measurableSet_lt (by fun_prop) measurable_const))]
      refine lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      simp only [CollisionKernel.B, K₀, maxwellGrazingKernel, one_mul]
      exact grazingKernel_ang_le K ε _
    refine h1.trans (le_of_eq ?_)
    rw [lintegral_prod _ hΨ.aemeasurable, lintegral_prod _ hΨ.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun v => ?_
    rw [← lintegral_sub_left_eq_self _ v,
      lintegral_prod (fun q : Vel 3 × S => Φ q * T v q)
        ((hΦm.mul (hTm.comp (measurable_const.prodMk measurable_id))).aemeasurable)]
    refine lintegral_congr fun u => lintegral_congr fun σ => ?_
    simp only [Ψ, Φ, T, z, sub_sub_cancel]
    by_cases hu : ‖u‖ < r
    · rw [indicator_of_mem (show ((v, v - u), σ) ∈ {x : Z | ‖x.1.1 - x.1.2‖ < r} by
        simpa using hu), if_pos hu]
      congr 1
      rw [← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp only [hpost]
    · rw [indicator_of_notMem (show ((v, v - u), σ) ∉ {x : Z | ‖x.1.1 - x.1.2‖ < r} by
        simpa using hu), if_neg hu, mul_zero, zero_mul]
  -- Step D–F: Plancherel and the swaps
  have hstepD : (∫⁻ v, ∫⁻ q : Vel 3 × S, Φ q * T v q ∂(volume.prod (sphereMeasure 3))) =
      ∫⁻ ξ, ‖Ĝ ξ‖ₑ ^ 2 * ∫⁻ q : Vel 3 × S, Φ q * ‖translationDiffSymbol (z q) ξ‖ₑ ^ 2
        ∂(volume.prod (sphereMeasure 3)) := by
    have hjoint : Measurable fun p : Vel 3 × (Vel 3 × S) => Φ p.2 * T p.1 p.2 :=
      (hΦm.comp measurable_snd).mul hTm
    have hτm : Measurable fun p : (Vel 3 × S) × Vel 3 =>
        Φ p.1 * (‖translationDiffSymbol (z p.1) p.2‖ₑ ^ 2 * ‖Ĝ p.2‖ₑ ^ 2) :=
      (hΦm.comp measurable_fst).mul (((measurable_translationDiffSymbol.comp
        ((hz.comp measurable_fst).prodMk measurable_snd)).enorm.pow_const 2).mul
          (hĜm.comp measurable_snd))
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    have hplan (q : Vel 3 × S) : ∫⁻ v, Φ q * T v q =
        ∫⁻ ξ, Φ q * (‖translationDiffSymbol (z q) ξ‖ₑ ^ 2 * ‖Ĝ ξ‖ₑ ^ 2) := by
      have hfin : Φ q ≠ ⊤ := by simp only [Φ]; split_ifs <;> simp
      calc ∫⁻ v, Φ q * T v q = Φ q * ∫⁻ v, T v q := lintegral_const_mul' _ _ hfin
        _ = Φ q * ∫⁻ ξ, ‖translationDiffSymbol (z q) ξ‖ₑ ^ 2 * ‖Ĝ ξ‖ₑ ^ 2 := by
            congr 1
            exact lintegral_enorm_sub_comp_add_right_sq hGc (z q)
        _ = _ := (lintegral_const_mul' _ _ hfin).symm
    simp_rw [hplan]
    rw [lintegral_lintegral_swap hτm.aemeasurable]
    refine lintegral_congr fun ξ => ?_
    have hfin : ‖Ĝ ξ‖ₑ ^ 2 ≠ ⊤ := by finiteness
    calc ∫⁻ x : Vel 3 × S, Φ x * (‖translationDiffSymbol (z x) ξ‖ₑ ^ 2 * ‖Ĝ ξ‖ₑ ^ 2)
          ∂(volume.prod (sphereMeasure 3))
        = ∫⁻ x : Vel 3 × S, Φ x * ‖translationDiffSymbol (z x) ξ‖ₑ ^ 2 * ‖Ĝ ξ‖ₑ ^ 2
          ∂(volume.prod (sphereMeasure 3)) := lintegral_congr fun x => by ring
      _ = (∫⁻ x : Vel 3 × S, Φ x * ‖translationDiffSymbol (z x) ξ‖ₑ ^ 2
          ∂(volume.prod (sphereMeasure 3))) * ‖Ĝ ξ‖ₑ ^ 2 := lintegral_mul_const' _ _ hfin
      _ = _ := mul_comm _ _
  -- Step G: the symbol
  have hstepG (ξ : Vel 3) : ∫⁻ q : Vel 3 × S, Φ q * ‖translationDiffSymbol (z q) ξ‖ₑ ^ 2
      ∂(volume.prod (sphereMeasure 3)) ≤
      C * ENNReal.ofReal (c * r ^ (2 * s)) * volume (ball (0 : Vel 3) 1) * ‖ξ‖ₑ ^ (2 * s) := by
    have hτ : Measurable fun q : Vel 3 × S => ‖translationDiffSymbol (z q) ξ‖ₑ ^ 2 :=
      ((measurable_translationDiffSymbol.comp (hz.prodMk measurable_const)).enorm.pow_const 2)
    rw [lintegral_prod (fun q : Vel 3 × S => Φ q * ‖translationDiffSymbol (z q) ξ‖ₑ ^ 2)
      (hΦm.mul hτ).aemeasurable]
    set B : ℝ≥0∞ := C * ENNReal.ofReal (c * (‖ξ‖ ^ (2 * s) * r ^ (2 * s)))
    have hpt (u : Vel 3) : ∫⁻ σ : S, Φ (u, σ) * ‖translationDiffSymbol (z (u, σ)) ξ‖ₑ ^ 2
        ∂sphereMeasure 3 ≤ (ball (0 : Vel 3) r).indicator (fun _ => B) u := by
      by_cases hu : ‖u‖ < r
      · rw [indicator_of_mem (mem_ball_zero_iff.2 hu)]
        simp only [Φ, if_pos hu, z]
        rcases eq_or_ne u 0 with rfl | hu0
        · simp only [norm_zero, zero_smul, sub_self, smul_zero, translationDiffSymbol_zero_left,
            enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            lintegral_const, zero_mul]
          exact zero_le
        refine (lintegral_sphere_translationDiffSymbol_le h hs hu0 ξ).trans ?_
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        simp only [c]
        have hu' : ‖u‖ ^ (2 * s) ≤ r ^ (2 * s) :=
          Real.rpow_le_rpow (norm_nonneg _) hu.le (by linarith)
        have : 0 ≤ 4 * angularMomentConst 3 s * Real.pi ^ (2 * s) * ‖ξ‖ ^ (2 * s) := by
          have := angularMomentConst_nonneg (d := 3) hs; positivity
        nlinarith
      · rw [indicator_of_notMem (by simpa using hu)]
        simp only [Φ, if_neg hu, zero_mul, lintegral_const, zero_mul]
        exact le_rfl
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    have hvol : volume (ball (0 : Vel 3) r) ≤ volume (ball (0 : Vel 3) 1) :=
      measure_mono (ball_subset_ball hr1)
    calc B * volume (ball (0 : Vel 3) r) ≤ B * volume (ball (0 : Vel 3) 1) := by gcongr
      _ = _ := by
        simp only [B]
        rw [show c * (‖ξ‖ ^ (2 * s) * r ^ (2 * s)) = c * r ^ (2 * s) * ‖ξ‖ ^ (2 * s) by ring,
          ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
        ring
  refine hstepA.trans (hstepD.le.trans ?_)
  unfold velocityFrequencyEnergy
  rw [← lintegral_const_mul' _ _ (by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne)]
  refine lintegral_mono fun ξ => ?_
  calc ‖Ĝ ξ‖ₑ ^ 2 * ∫⁻ q : Vel 3 × S, Φ q * ‖translationDiffSymbol (z q) ξ‖ₑ ^ 2
        ∂(volume.prod (sphereMeasure 3))
      ≤ ‖Ĝ ξ‖ₑ ^ 2 * (C * ENNReal.ofReal (c * r ^ (2 * s)) * volume (ball (0 : Vel 3) 1) *
          ‖ξ‖ₑ ^ (2 * s)) := mul_le_mul_right (hstepG ξ) _
    _ = _ := by ring

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedDissipation.WeightDifference
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedDissipation.CollisionIntegrals
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.CutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-!
# AMSY Proposition 4.7, part 1: the pairing, the pointwise inequality and the main terms

AMSY Proposition 4.7 (pp. 28–31): with `b₁ = b 1_{θ > ε}`, `Φ₁ = Φ χ`, `Φ₂ = Φ (1 - χ)` and
`χ = 1` on `[δ, δ⁻¹]`,

  `⟨L_{Φ₂,b₁} h - Q⁻_{Φ₁,b₁}(µ, h), h ⟨v⟩^{2k}⟩
     ≤ -(c/4) ‖(1 - cos^{2k-3-γ}(θ/2) - 2(1 + ν) sin^{k-(3+γ)/2}(θ/2)) b₁‖ ‖⟨v⟩^{k+γ/2} h‖²`

for `δ` small (depending on `ε`, `k`, `ν`). Here the pairing is `tailPairing` (the paper's
weak form, `∫ (µ⋆ h + µ h⋆)(W′ - W) dµ_{Φ₂b₁} - ∫ µ⋆ h W dµ_{Φ₁b₁}`, `W = ⟨v⟩^{2k} h`), and the
angular coefficient is `tailCoefficient` (`π ∫_{-1}^{1}` of the bracket times `b₁`).

## Proof (the paper's)

Pointwise on the collision variables (`tail_integrand_le`), with `H = ⟨v⟩^k h`,
`a = cos^k(θ/2)`, `s = sin(θ/2)`, `p = (3 + γ)/2`:

* the gain `µ⋆ h W′` is split by Cauchy–Schwarz with the weight `a` ((4.32) with
  `ν(θ) = cos^{-2k}(θ/2)`), and `Φ₂ ≤ Φ` on the square `(a H′)²`; together with the loss
  `-Φ µ⋆ H²` this is `½ ∫ µ⋆ ((a H′)² - H²) dµ_{Φ b₁} = -½ L X` (the square identity (3.16) of
  `Coercivity/WeightedMoment`), `X = ∫ µ⋆ ∫ |v - v⋆|^γ H²`;
* `Q_{Φ₂,b₁}(h, µ)` uses (4.28): the main part `(1 + ν) s^k |H⋆| |H′|` is split by
  Cauchy–Schwarz with `s^{∓p}` and the singular change `v⋆ ↦ v′` ((4.31)); both halves give
  `(1 + ν) M X`, `M = 2π ∫ b₁ s^{k-p}`;
* all the other terms carry `Φ₂ ≤ 4 δ^γ ⟨v⟩^{2γ} ⟨v⋆⟩^{2γ}` ((4.27), (4.30), (4.33)) and are
  `≤ δ^γ C_ε ‖⟨v⟩^{k+γ/2} h‖²`;
* `∫ µ⋆ |u|^γ ≥ c ⟨v⟩^γ` gives `X ≥ c ‖⟨v⟩^{k+γ/2} h‖²`, and `δ` is chosen last.

## Repairs and deviations (recorded in the design note)

* The paper allows any `0 < ν ≤ 1`; the coefficient is positive only when
  `2(1 + ν) 2^{-(2k-7-γ)/4} < 1` (its own remark before the proof), so the statement assumes
  `0 < tailCoefficient` (proved for small `ν` and `ε` in `Dissipativity`).
* (4.33): the second-order expansion averaged over the azimuth is replaced by the one-sided
  first-order bound `bracket_postVel_rpow_le`; the error still carries `δ^γ` and its constant
  may depend on `ε`, which is all the choice of `δ` needs.
* Only `δ ≤ δ₀(ε, k, ν)` is used, never the paper's explicit `δ^{γ/2} ∈ (0, C ε^{2s})`.
-/

open MeasureTheory Set PDEResLib Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `Vel 3`. -/
local notation "S" => sphere (0 : Vel 3) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S

/-! ### The pairing and the angular coefficient -/

/-- **AMSY's `⟨-B₁ h, h ⟨v⟩^{2k}⟩ = ⟨L_{Φ₂,b₁} h - Q⁻_{Φ₁,b₁}(µ, h), h ⟨v⟩^{2k}⟩`** in weak
form: `∫ (µ⋆ h + µ h⋆)(W′ - W) dµ_{Φ₂b₁} - ∫ µ⋆ h W dµ_{Φ₁b₁}`, `W = ⟨v⟩^{2k} h`. -/
def tailPairing (K : CollisionKernel 3) (χ : SpeedCutoff) (ε k : ℝ) (f : V → ℝ) : ℝ :=
  (∫ x, (stdMaxwellian 3 x.1.2 * f x.1.1 + stdMaxwellian 3 x.1.1 * f x.1.2) *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ (2 * k) * f (postVel x.1.1 x.1.2 x.2) -
        bracket x.1.1 ^ (2 * k) * f x.1.1) ∂(tailKernel K χ ε).collisionMeasure) -
    ∫ x, stdMaxwellian 3 x.1.2 * f x.1.1 * (bracket x.1.1 ^ (2 * k) * f x.1.1)
      ∂(cutoffKernel K χ ε).collisionMeasure

/-- `sin(θ/2)` as a function of `t = cos θ`. -/
def sinHalf (t : ℝ) : ℝ := Real.sqrt ((1 - t) / 2)

/-- **The angular coefficient of Proposition 4.7**,
`π ∫_{-1}^{1} b₁(t) (1 - cos^{2k-3-γ}(θ/2) - 2 (1 + ν) sin^{k-(3+γ)/2}(θ/2)) dt`. -/
def tailCoefficient (K : CollisionKernel 3) (ε k γ ν : ℝ) : ℝ :=
  Real.pi * ∫ t in Ioo (-1 : ℝ) 1, (K.angularTruncation ε).ang t *
    (1 - commutatorCosine (2 * k - 3 - γ) t - 2 * (1 + ν) * sinHalf t ^ (k - (3 + γ) / 2))

/-! ### The pointwise inequality -/

/-- `s^k |x| |y| ≤ ½ (s^{k-p} x² + s^{k+p} y²)` for `s ≥ 0`, `p ≤ k`. -/
theorem rpow_mul_abs_mul_abs_le {s k p x y : ℝ} (hs : 0 ≤ s) (hk : 0 < k) :
    s ^ k * |x| * |y| ≤ (s ^ (k - p) * x ^ 2 + s ^ (k + p) * y ^ 2) / 2 := by
  have h1 : s ^ ((k - p) / 2) * s ^ ((k + p) / 2) = s ^ k := by
    rw [← Real.rpow_add' hs (by linarith)]; ring_nf
  have h2 : (s ^ ((k - p) / 2)) ^ 2 = s ^ (k - p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; ring_nf
  have h3 : (s ^ ((k + p) / 2)) ^ 2 = s ^ (k + p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; ring_nf
  have h := sq_nonneg (s ^ ((k - p) / 2) * |x| - s ^ ((k + p) / 2) * |y|)
  rw [← h1, ← h2, ← h3, ← sq_abs x, ← sq_abs y]
  nlinarith

/-- **The pointwise inequality of Proposition 4.7**, with all quantities at one collision
point: `B = B₁ + B₂` the three kernel values, `m_v = µ(v)`, `m_w = µ(v⋆)`, the brackets
`w_v = ⟨v⟩^k`, `w_p = ⟨v′⟩^k`, `w_w = ⟨v⋆⟩^k`, `a = cos^k(θ/2)`, the weight difference
`|w_p - w_v| ≤ (1 + ν) s^k w_w + E₀` (4.28) and the Cauchy–Schwarz split of `s^k`. -/
theorem tail_integrand_le {B B₁ B₂ mv mw fv fw fp wv wp ww a sk skm skp E₀ ν : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB : B₁ + B₂ = B) (hmv : 0 ≤ mv) (hmw : 0 ≤ mw)
    (ha : 0 < a) (hww : 0 ≤ ww) (hwv : 0 ≤ wv) (hν : 0 ≤ ν) (hsk0 : 0 ≤ sk)
    (hdiff : |wp - wv| ≤ (1 + ν) * sk * ww + E₀)
    (hcs : sk * |ww * fw| * |wp * fp| ≤ (skm * (ww * fw) ^ 2 + skp * (wp * fp) ^ 2) / 2) :
    B₂ * ((mw * fv + mv * fw) * (wp * (wp * fp) - wv * (wv * fv))) -
        B₁ * (mw * fv * (wv * (wv * fv))) ≤
      B * mw * ((a * (wp * fp)) ^ 2 - (wv * fv) ^ 2) / 2 +
        (1 + ν) / 2 * (B * mv * (skm * (ww * fw) ^ 2 + skp * (wp * fp) ^ 2)) +
        B₂ * mw * fv ^ 2 * (wp ^ 2 / a ^ 2 - wv ^ 2) / 2 +
        B₂ * mv * |fw| * (E₀ * |wp * fp| + wv * (|wp * fp| + |wv * fv|)) := by
  set Hv := wv * fv
  set Hp := wp * fp
  set Hw := ww * fw
  have hBB : B₂ ≤ B := by linarith
  -- the gain with weight `a`
  have h1 : mw * fv * (wp * Hp) ≤ mw * ((a * Hp) ^ 2 / 2 + fv ^ 2 * wp ^ 2 / a ^ 2 / 2) := by
    have h := sq_nonneg (a * Hp - fv * wp / a)
    have e : (fv * wp / a) ^ 2 = fv ^ 2 * wp ^ 2 / a ^ 2 := by rw [div_pow, mul_pow]
    have e2 : (a * Hp) * (fv * wp / a) = fv * (wp * Hp) := by field_simp
    nlinarith [mul_nonneg hmw (sq_nonneg (a * Hp - fv * wp / a))]
  have h2 : B₂ * (mw * (a * Hp) ^ 2 / 2) ≤ B * (mw * (a * Hp) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right hBB (by positivity)
  -- the weight difference
  have h3 : |wp * Hp - wv * Hv| ≤ |Hp| * ((1 + ν) * sk * ww + E₀) + wv * (|Hp| + |Hv|) := by
    have e : wp * Hp - wv * Hv = Hp * (wp - wv) + wv * (Hp - Hv) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg hwv]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) hwv
  have h4 : mv * fw * (wp * Hp - wv * Hv) ≤ mv * |fw| * |wp * Hp - wv * Hv| := by
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hmv
    rw [← abs_mul]; exact le_abs_self _
  have hsk : |fw| * |Hp| * ((1 + ν) * sk * ww) = (1 + ν) * (sk * |Hw| * |Hp|) := by
    simp only [Hw, abs_mul, abs_of_nonneg hww]; ring
  have h5 : B₂ * (mv * ((1 + ν) * (sk * |Hw| * |Hp|))) ≤
      B * (mv * ((1 + ν) * ((skm * Hw ^ 2 + skp * Hp ^ 2) / 2))) := by
    refine mul_le_mul hBB ?_ (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by linarith)) hmv
  have hfv : fv * (wv * Hv) = Hv ^ 2 := by simp only [Hv]; ring
  have hH2 : B₂ * mw * Hv ^ 2 = B₂ * mw * fv ^ 2 * wv ^ 2 := by simp only [Hv]; ring
  have hloss : 0 ≤ B₂ * mw * Hv ^ 2 := by positivity
  calc B₂ * ((mw * fv + mv * fw) * (wp * Hp - wv * Hv)) - B₁ * (mw * fv * (wv * Hv))
      = B₂ * (mw * fv * (wp * Hp)) + B₂ * (mv * fw * (wp * Hp - wv * Hv)) -
          B * mw * Hv ^ 2 := by
        have e1 : mw * fv * (wv * Hv) = mw * Hv ^ 2 := by rw [mul_assoc, hfv]
        rw [e1, ← hB]; ring
    _ ≤ B₂ * (mw * ((a * Hp) ^ 2 / 2 + fv ^ 2 * wp ^ 2 / a ^ 2 / 2)) +
          B₂ * (mv * |fw| * (|Hp| * ((1 + ν) * sk * ww + E₀) + wv * (|Hp| + |Hv|))) -
          B * mw * Hv ^ 2 :=
        sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left h1 hB₂)
          (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
            hB₂)) _
    _ = B₂ * (mw * (a * Hp) ^ 2 / 2) + B₂ * mw * fv ^ 2 * (wp ^ 2 / a ^ 2) / 2 +
          B₂ * (mv * ((1 + ν) * (sk * |Hw| * |Hp|))) +
          B₂ * mv * |fw| * (E₀ * |Hp| + wv * (|Hp| + |Hv|)) - B * mw * Hv ^ 2 := by
        rw [show B₂ * (mv * ((1 + ν) * (sk * |Hw| * |Hp|))) =
          B₂ * (mv * (|fw| * |Hp| * ((1 + ν) * sk * ww))) by rw [hsk]]
        ring
    _ ≤ B * (mw * (a * Hp) ^ 2 / 2) + B₂ * mw * fv ^ 2 * (wp ^ 2 / a ^ 2) / 2 +
          B * (mv * ((1 + ν) * ((skm * Hw ^ 2 + skp * Hp ^ 2) / 2))) +
          B₂ * mv * |fw| * (E₀ * |Hp| + wv * (|Hp| + |Hv|)) -
          (B * mw * Hv ^ 2 / 2 + B₂ * mw * Hv ^ 2 / 2) := by
        have : B₂ * mw * Hv ^ 2 ≤ B * mw * Hv ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBB hmw) (sq_nonneg _)
        linarith
    _ = _ := by rw [hH2]; ring

/-! ### Angular facts -/

/-- `collisionCos x` belongs to `Icc (-1 : ℝ) 1`. -/
theorem collisionCos_mem_Icc (x : Z) : collisionCos x ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (abs_inner_div_norm_le_one _ (norm_eq_of_mem_sphere x.2))

/-- If `t ∈ Icc (-1 : ℝ) 1`, then `Real.sin (Real.arccos t / 2)` equals `sinHalf t`. -/
theorem sin_arccos_div_two {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    Real.sin (Real.arccos t / 2) = sinHalf t := by
  rw [Real.sin_half_eq_sqrt (Real.arccos_nonneg t)
    (by linarith [Real.arccos_le_pi t, Real.pi_pos]), Real.cos_arccos ht.1 ht.2]
  rfl

/-- If `t ∈ Icc (-1 : ℝ) 1`, then `Real.cos (Real.arccos t / 2)` equals the square root of `(1 +
t) / 2`. -/
theorem cos_arccos_div_two {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    Real.cos (Real.arccos t / 2) = Real.sqrt ((1 + t) / 2) := by
  rw [Real.cos_half (by linarith [Real.arccos_nonneg t, Real.pi_pos]) (Real.arccos_le_pi t),
    Real.cos_arccos ht.1 ht.2]

/-- `sinHalf t` is nonnegative. -/
theorem sinHalf_nonneg (t : ℝ) : 0 ≤ sinHalf t := Real.sqrt_nonneg _

/-- If `-1 ≤ t`, then `sinHalf t` is bounded above by `1`. -/
theorem sinHalf_le_one {t : ℝ} (ht : -1 ≤ t) : sinHalf t ≤ 1 :=
  Real.sqrt_le_one.2 (by linarith)

/-- If `K` is forward supported and `t ∈ Ico (-1 : ℝ) 0`, then `(K.angularTruncation ε).ang t`
vanishes. -/
theorem angularTruncation_ang_eq_zero_of_neg {K : CollisionKernel 3} (hfwd : IsForwardSupported K)
    (ε : ℝ) {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 0) : (K.angularTruncation ε).ang t = 0 := by
  change Boltzmann.angularTruncation (fun _ t => K.ang t) ε 0 t = 0
  unfold Boltzmann.angularTruncation
  split_ifs
  · exact hfwd.ang_eq_zero ht
  · rfl

/-- If `0 < ε`, then `(K.angularTruncation ε).ang 1` vanishes. -/
theorem angularTruncation_ang_one (K : CollisionKernel 3) {ε : ℝ} (hε : 0 < ε) :
    (K.angularTruncation ε).ang 1 = 0 := by
  change Boltzmann.angularTruncation (fun _ t => K.ang t) ε 0 1 = 0
  unfold Boltzmann.angularTruncation
  rw [Real.arccos_one, if_neg (not_lt.2 hε.le)]

/-- The kernel of the angular truncation at a collision point: `|u|^γ b₁(cos θ)`. -/
theorem angularTruncation_B_eq {K : CollisionKernel 3} {γ : ℝ}
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (ε : ℝ) (x : Z) :
    (K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 =
      collisionSpeedPow γ x * (K.angularTruncation ε).ang (collisionCos x) := by
  change K.kin ‖x.1.1 - x.1.2‖ * _ = _
  rw [hkin _ (norm_nonneg _)]
  rfl

/-! ### Weights -/

/-- `∫⁻ v : V, ENNReal.ofReal (bracket v ^ (-4 : ℝ))` is finite. -/
theorem lintegral_bracket_rpow_neg_four_ne_top :
    ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (-4 : ℝ)) ≠ ⊤ := by
  have hi := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) (r := 4)
    (by simp [Vel]; norm_num)
  refine (hi.congr (ae_of_all _ fun v => ?_)).lintegral_lt_top.ne
  rw [bracket_rpow_eq]

/-- `∫⁻ v, ENNReal.ofReal (bracket v ^ q * f v ^ 2)` is finite. -/
theorem lintegral_bracket_rpow_mul_sq_ne_top (q : ℝ) (f : 𝓢(V, ℝ)) :
    ∫⁻ v, ENNReal.ofReal (bracket v ^ q * f v ^ 2) ≠ ⊤ := by
  let g := SchwartzMap.smulLeftCLM ℝ f f
  have hg (v : V) : g v = f v ^ 2 := by
    exact (SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth f v).trans (pow_two _).symm
  refine ((weightedSchwartzCLM q g).integrable.congr (ae_of_all _ fun v => ?_)).lintegral_lt_top.ne
  rw [weightedSchwartzCLM_apply, hg]

/-- `µ(v) ⟨v⟩^q ≤ c ⟨v⟩^{-4}`. -/
theorem exists_stdMaxwellian_mul_bracket_rpow_le (q : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v : V, stdMaxwellian 3 v * bracket v ^ q ≤ c * bracket v ^ (-4 : ℝ) := by
  obtain ⟨c, hc⟩ := exists_sqrt_stdMaxwellian_mul_bracket_rpow_le (d := 3) (q + 4)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  refine ⟨c, hc0, fun v => ?_⟩
  have h1 := hc v
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (bracket_rpow_nonneg _ _))] at h1
  have hb := bracket_pos v
  have hsq : stdMaxwellian 3 v ≤ Real.sqrt (stdMaxwellian 3 v) := by
    have h0 := (stdMaxwellian_pos v).le
    have h1 := stdMaxwellian_le_one v
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (stdMaxwellian 3 v),
      Real.sqrt_le_one.2 h1]
  have e : bracket v ^ q = bracket v ^ (q + 4) * bracket v ^ (-4 : ℝ) := by
    rw [← Real.rpow_add hb]; ring_nf
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans h1

/-! ### The main terms -/

/-- `X = ∫ µ(v) ∫ |v - w|^γ H(w)²`, the common factor of the main terms. -/
def tailMoment (γ : ℝ) (H : V → ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (stdMaxwellian 3 v) *
    ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (H w ^ 2)

/-- The angular factor `M = 2π ∫ b₁ s^{k-p}` of the main gain terms. -/
def tailGainMoment (K : CollisionKernel 3) (ε q : ℝ) : ℝ≥0∞ :=
  angularIntegral fun t =>
    ENNReal.ofReal ((K.angularTruncation ε).ang t * sinHalf t ^ q)

/-- **The two halves of (4.31)**: `∫ B µ (s^{k-p} H⋆² + s^{k+p} H′²) = 2 M X` (zonal formula
for the first, the singular change `v⋆ ↦ v′` for the second). -/
theorem lintegral_tail_gain_eq {K : CollisionKernel 3} {γ ε k p : ℝ} (hb : Measurable K.ang)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hε : 0 < ε) (hp : p = (3 + γ) / 2)
    {H : V → ℝ} (hH : Measurable H) :
    ∫⁻ x, ENNReal.ofReal ((K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 *
        stdMaxwellian 3 x.1.1 * (sinHalf (collisionCos x) ^ (k - p) * H x.1.2 ^ 2 +
          sinHalf (collisionCos x) ^ (k + p) * H (postVel x.1.1 x.1.2 x.2) ^ 2)) ∂collisionBase =
      2 * tailGainMoment K ε (k - p) * tailMoment γ H := by
  set b := (K.angularTruncation ε).ang
  have hb₁ : Measurable b := K.measurable_angularTruncation_ang hb ε
  have hb0 (t : ℝ) : 0 ≤ b t := (K.angularTruncation ε).ang_nonneg t
  have hsh : Measurable sinHalf := by unfold sinHalf; fun_prop
  have hmu : Measurable (stdMaxwellian 3) := continuous_stdMaxwellian.measurable
  have hBx (x : Z) := angularTruncation_B_eq hkin ε x
  have hsp (x : Z) : 0 ≤ collisionSpeedPow γ x := Real.rpow_nonneg (norm_nonneg _) _
  -- split into the two halves
  have hsplit (x : Z) : ENNReal.ofReal ((K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 *
        stdMaxwellian 3 x.1.1 * (sinHalf (collisionCos x) ^ (k - p) * H x.1.2 ^ 2 +
          sinHalf (collisionCos x) ^ (k + p) * H (postVel x.1.1 x.1.2 x.2) ^ 2)) =
      ENNReal.ofReal (b (collisionCos x) * sinHalf (collisionCos x) ^ (k - p)) *
          ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ * stdMaxwellian 3 x.1.1 * H x.1.2 ^ 2) +
        ENNReal.ofReal (collisionSpeedPow γ x) *
          ENNReal.ofReal (b (collisionCos x) * sinHalf (collisionCos x) ^ (k + p)) *
          ENNReal.ofReal (stdMaxwellian 3 x.1.1) *
          ENNReal.ofReal (H (postVel x.1.1 x.1.2 x.2) ^ 2) := by
    have h1 := hb0 (collisionCos x)
    have h2 (q : ℝ) : 0 ≤ sinHalf (collisionCos x) ^ q := Real.rpow_nonneg (sinHalf_nonneg _) _
    have h3 := (stdMaxwellian_pos x.1.1).le
    have h4 : 0 ≤ ‖x.1.1 - x.1.2‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    rw [hBx, ← ENNReal.ofReal_mul (mul_nonneg h1 (h2 _)), ← ENNReal.ofReal_mul (hsp x),
      ← ENNReal.ofReal_mul (mul_nonneg (hsp x) (mul_nonneg h1 (h2 _))),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hsp x) (mul_nonneg h1 (h2 _))) h3),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h1 (h2 _))
        (mul_nonneg (mul_nonneg h4 h3) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (mul_nonneg (hsp x) (mul_nonneg h1 (h2 _))) h3) (sq_nonneg _))]
    congr 1
    simp only [collisionSpeedPow]
    ring
  simp_rw [hsplit]
  have hm1 : Measurable fun x : Z =>
      ENNReal.ofReal (b (collisionCos x) * sinHalf (collisionCos x) ^ (k - p)) *
        ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ γ * stdMaxwellian 3 x.1.1 * H x.1.2 ^ 2) :=
    ((hb₁.comp measurable_collisionCos).mul
      ((hsh.comp measurable_collisionCos).pow_const _)).ennreal_ofReal.mul
      ((((by fun_prop : Measurable fun x : Z => ‖x.1.1 - x.1.2‖ ^ γ)).mul
        (hmu.comp (by fun_prop))).mul ((hH.comp (by fun_prop)).pow_const 2)).ennreal_ofReal
  rw [lintegral_add_left hm1]
  -- first half: zonal formula
  have hP : Measurable fun y : V × V =>
      ENNReal.ofReal (‖y.1 - y.2‖ ^ γ * stdMaxwellian 3 y.1 * H y.2 ^ 2) :=
    ((((by fun_prop : Measurable fun y : V × V => ‖y.1 - y.2‖ ^ γ)).mul
      (hmu.comp measurable_fst)).mul ((hH.comp measurable_snd).pow_const 2)).ennreal_ofReal
  have h1 := lintegral_angular_mul_pair
    (b := fun t => ENNReal.ofReal (b t * sinHalf t ^ (k - p)))
    ((hb₁.mul (hsh.pow_const _)).ennreal_ofReal) hP
  -- second half: singular change
  have hb₂ : Measurable fun t => ENNReal.ofReal (b t * sinHalf t ^ (k + p)) :=
    (hb₁.mul (hsh.pow_const _)).ennreal_ofReal
  have hb1 : ENNReal.ofReal (b 1 * sinHalf 1 ^ (k + p)) = 0 := by
    rw [show b 1 = 0 from angularTruncation_ang_one K hε, zero_mul, ENNReal.ofReal_zero]
  have h2 := lintegral_angular_mul_postVel_partner hb₂ hb1 γ (A := fun v =>
    ENNReal.ofReal (stdMaxwellian 3 v)) (G := fun w => ENNReal.ofReal (H w ^ 2))
    hmu.ennreal_ofReal ((hH.pow_const 2).ennreal_ofReal)
  have hang : angularIntegral (fun t => ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) *
      ENNReal.ofReal (b t * sinHalf t ^ (k + p))) = tailGainMoment K ε (k - p) := by
    unfold tailGainMoment angularIntegral
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hpos : 0 < sinHalf t := Real.sqrt_pos.2 (by linarith [ht.2])
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
    congr 1
    change sinHalf t ^ (-γ - 3) * (b t * sinHalf t ^ (k + p)) = b t * sinHalf t ^ (k - p)
    rw [mul_left_comm, ← Real.rpow_add hpos, hp]
    ring_nf
  rw [h1, h2, hang]
  have hX : ∫⁻ y : V × V, ENNReal.ofReal (‖y.1 - y.2‖ ^ γ * stdMaxwellian 3 y.1 * H y.2 ^ 2)
      ∂((volume : Measure V).prod volume) = tailMoment γ H := by
    rw [lintegral_prod _ hP.aemeasurable]
    unfold tailMoment
    refine lintegral_congr fun v => ?_
    change ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ γ * stdMaxwellian 3 v * H w ^ 2) = _
    rw [← lintegral_const_mul _ (f := fun w =>
      ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (H w ^ 2))
      (((by fun_prop : Measurable fun w : V => ‖v - w‖ ^ γ)
      ).ennreal_ofReal.mul ((hH.pow_const 2).ennreal_ofReal))]
    refine lintegral_congr fun w => ?_
    have := (stdMaxwellian_pos v).le
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul this]
    congr 1
    ring
  have e : (angularIntegral fun t => ENNReal.ofReal (b t * sinHalf t ^ (k - p))) =
      tailGainMoment K ε (k - p) := rfl
  rw [hX, e]
  unfold tailMoment
  ring

end KineticTheory.Boltzmann.AMSY

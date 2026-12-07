import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedDissipation.TailError

/-!
# AMSY Proposition 4.7: the weighted tail part `-B₁`

AMSY Proposition 4.7 (pp. 28–31): with `b₁ = b 1_{θ > ε}`, `Φ₁ = Φ χ`, `Φ₂ = Φ (1 - χ)` and
`χ = 1` on `[δ, δ⁻¹]`,

  `⟨L_{Φ₂,b₁} h - Q⁻_{Φ₁,b₁}(µ, h), h ⟨v⟩^{2k}⟩
     ≤ -(c/4) ‖(1 - cos^{2k-3-γ}(θ/2) - 2(1 + ν) sin^{k-(3+γ)/2}(θ/2)) b₁‖ ‖⟨v⟩^{k+γ/2} h‖²`

for `δ ≤ δ₀(ε, k, ν)`. The pairing is `tailPairing`, the angular coefficient
`tailCoefficient`; the statement is `exists_tailPairing_le`.

## Proof

The pointwise inequality (`tailIntegrand_le`) combines `tail_integrand_le` (the Cauchy–Schwarz
steps (4.31)–(4.32) and the weight difference (4.28)) with `tail_error_le` (the `δ^γ` terms
(4.27), (4.30), (4.33)). Integrating:

* the square term is `½ ∫ µ⋆ ((a H′)² - H²) dµ_{Φ b₁} = -½ L X` (`Coercivity/WeightedMoment`,
  identity (3.16) at the cutoff `ε`);
* the gain term is `(1 + ν) M X` (`lintegral_tail_gain_eq`);
* the error term is `δ^γ C_ε ‖⟨v⟩^{k+γ/2} h‖²`;

and `X ≥ c ‖⟨v⟩^{k+γ/2} h‖²` (`Coercivity/KineticMoment`). With `tailCoefficient = ½ L - (1+ν) M`
and `δ` small, the claim follows with `c/2` in place of the paper's `c/4` (the normalization
of `‖·‖_{L¹_θ}` differs by a factor `2`).

## Hypotheses (weaker than or equal to the paper's)

Tail bound, forward support, `Φ = |u|^γ` (`Measurable K.kin`), `0 < γ ≤ 1`, `k ≥ 4` (the paper:
`k > 4 + (3+γ)/2`), `0 < ν ≤ 1`, `0 < ε ≤ π`, and `0 < tailCoefficient` (the positivity the
paper asserts before the proof, true for small `ν` when `k > (11+γ)/2`, see `Dissipativity`).
Any `χ` with `χ = 1` on `[δ, δ⁻¹]`.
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

/-! ### The integrands -/

section Integrands

variable (K : CollisionKernel 3) (χ : SpeedCutoff) (ε k γ ν : ℝ) (f : V → ℝ)

/-- The integrand of `tailPairing` against `dv dv⋆ dσ`. -/
def tailIntegrand (x : Z) : ℝ :=
  (tailKernel K χ ε).B (x.1.1 - x.1.2) x.2 *
      ((stdMaxwellian 3 x.1.2 * f x.1.1 + stdMaxwellian 3 x.1.1 * f x.1.2) *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ (2 * k) * f (postVel x.1.1 x.1.2 x.2) -
          bracket x.1.1 ^ (2 * k) * f x.1.1)) -
    (cutoffKernel K χ ε).B (x.1.1 - x.1.2) x.2 *
      (stdMaxwellian 3 x.1.2 * f x.1.1 * (bracket x.1.1 ^ (2 * k) * f x.1.1))

/-- `½ B µ⋆ ((a H′)² - H²)`, `B = |u|^γ b₁`, `H = ⟨·⟩^k f`, `a = cos^k(θ/2)`. -/
def tailSquareTerm (x : Z) : ℝ :=
  (K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 * (stdMaxwellian 3 x.1.2 *
    ((commutatorCosine k (collisionCos x) *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ k * f (postVel x.1.1 x.1.2 x.2))) ^ 2 -
      (bracket x.1.1 ^ k * f x.1.1) ^ 2)) / 2

/-- `(1 + ν)/2 · B µ (s^{k-p} H⋆² + s^{k+p} H′²)`, `p = (3 + γ)/2`. -/
def tailGainTerm (x : Z) : ℝ :=
  (1 + ν) / 2 * ((K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 * stdMaxwellian 3 x.1.1 *
    (sinHalf (collisionCos x) ^ (k - (3 + γ) / 2) * (bracket x.1.2 ^ k * f x.1.2) ^ 2 +
      sinHalf (collisionCos x) ^ (k + (3 + γ) / 2) *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ k * f (postVel x.1.1 x.1.2 x.2)) ^ 2))

/-- `b₁(cos θ) (F(v) ρ(v⋆) + ρ(v) F(v⋆) + ρ(v) F(v′))`, `F = ⟨·⟩^{2k+γ} f²`, `ρ = ⟨·⟩^{-4}`. -/
def tailErrorShape (x : Z) : ℝ :=
  (K.angularTruncation ε).ang (collisionCos x) *
    (bracket x.1.1 ^ (2 * k + γ) * f x.1.1 ^ 2 * bracket x.1.2 ^ (-4 : ℝ) +
      bracket x.1.1 ^ (-4 : ℝ) * (bracket x.1.2 ^ (2 * k + γ) * f x.1.2 ^ 2) +
      bracket x.1.1 ^ (-4 : ℝ) * (bracket (postVel x.1.1 x.1.2 x.2) ^ (2 * k + γ) *
        f (postVel x.1.1 x.1.2 x.2) ^ 2))

end Integrands

/-- `bracket y ^ (2 * k) * g` equals `bracket y ^ k * (bracket y ^ k * g)`. -/
theorem bracket_rpow_two_mul_mul (y : V) (k g : ℝ) :
    bracket y ^ (2 * k) * g = bracket y ^ k * (bracket y ^ k * g) := by
  rw [← mul_assoc, ← Real.rpow_add (bracket_pos y), two_mul]

/-! ### The pointwise inequality -/

/-- **Pointwise inequality of Proposition 4.7**: the integrand of `tailPairing` is bounded by
the square term, the gain term and `δ^γ c_E` times the error shape. -/
theorem tailIntegrand_le {K : CollisionKernel 3} {χ : SpeedCutoff} {ε k γ ν δ C₄ cμ : ℝ}
    (hfwd : IsForwardSupported K) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ)
    (hγ₁ : γ ≤ 1) (hk : 4 ≤ k) (hν : 0 ≤ ν) (hδ : 0 < δ)
    (hχ : ∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) (hC₄ : 0 ≤ C₄)
    (h428 : ∀ v w σ : V, ‖σ‖ = 1 →
      |bracket (postVel v w σ) ^ k - bracket v ^ k| ≤
        (1 + ν) * Real.sin (deviationAngle (v - w) σ / 2) ^ k * bracket w ^ k +
          C₄ * Real.sin (deviationAngle (v - w) σ / 2) * bracket v ^ k * bracket w)
    (hcμ : ∀ y : V, stdMaxwellian 3 y * bracket y ^ (2 * k + 2 * γ) ≤
      cμ * bracket y ^ (-4 : ℝ)) (f : V → ℝ) (x : Z) :
    tailIntegrand K χ ε k f x ≤ tailSquareTerm K ε k f x + tailGainTerm K ε k γ ν f x +
      δ ^ γ * ((2 ^ (k + 1) * (5 * k * 6 ^ (k - 1)) + 2 * C₄ + 4) * cμ) *
        tailErrorShape K ε k γ f x := by
  obtain ⟨⟨v, w⟩, σ⟩ := x
  have hσ : ‖(σ : V)‖ = 1 := norm_eq_of_mem_sphere σ
  set t := collisionCos ((v, w), σ)
  have ht : t ∈ Icc (-1 : ℝ) 1 := collisionCos_mem_Icc _
  set b := (K.angularTruncation ε).ang t
  have hb0 : 0 ≤ b := (K.angularTruncation ε).ang_nonneg t
  set p := postVel v w σ
  have hdev : deviationAngle (v - w) σ = Real.arccos t := rfl
  set sn := sinHalf t
  have hsn : Real.sin (deviationAngle (v - w) σ / 2) = sn := by
    rw [hdev]; exact sin_arccos_div_two ht
  have hsn0 : 0 ≤ sn := sinHalf_nonneg t
  have hsn1 : sn ≤ 1 := sinHalf_le_one ht.1
  set r := ‖v - w‖
  have hr : 0 ≤ r := norm_nonneg _
  -- the three kernel values
  have hB : (K.angularTruncation ε).B (v - w) σ = r ^ γ * b := by
    have := angularTruncation_B_eq hkin ε ((v, w), σ); exact this
  have hB₂ : (tailKernel K χ ε).B (v - w) σ = r ^ γ * (1 - χ r) * b := by
    change K.kin r * (1 - χ r) * _ = _
    rw [hkin r hr]
    rfl
  have hB₁ : (cutoffKernel K χ ε).B (v - w) σ = r ^ γ * χ r * b := by
    change K.kin r * χ r * _ = _
    rw [hkin r hr]
    rfl
  have hχ0 := χ.nonneg r
  have hχ1 := χ.one_sub_nonneg r
  have hrγ : 0 ≤ r ^ γ := Real.rpow_nonneg hr γ
  by_cases hbz : b = 0
  · -- no collisions at this angle
    have hLHS : tailIntegrand K χ ε k f ((v, w), σ) = 0 := by
      unfold tailIntegrand; rw [hB₂, hB₁, hbz]; ring
    have hS : tailSquareTerm K ε k f ((v, w), σ) = 0 := by
      unfold tailSquareTerm; rw [hB, hbz]; ring
    have hG : tailGainTerm K ε k γ ν f ((v, w), σ) = 0 := by
      unfold tailGainTerm; rw [hB, hbz]; ring
    have hE : tailErrorShape K ε k γ f ((v, w), σ) = 0 := by
      unfold tailErrorShape; change b * _ = 0; rw [hbz, zero_mul]
    rw [hLHS, hS, hG, hE]; simp
  -- `cos θ ≥ 0` on the support of `b₁`
  have ht0 : 0 ≤ t := by
    by_contra hneg
    exact hbz (angularTruncation_ang_eq_zero_of_neg hfwd ε ⟨ht.1, lt_of_not_ge hneg⟩)
  set c := Real.cos (Real.arccos t / 2)
  have hc : c = Real.sqrt ((1 + t) / 2) := cos_arccos_div_two ht
  have hc2 : Real.sqrt (1 / 2) ≤ c := by
    rw [hc]; exact Real.sqrt_le_sqrt (by linarith)
  have hc0 : 0 < c := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hc2
  set a := commutatorCosine k t
  have ha : a = c ^ k := rfl
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 k
  have hk0 : 0 < k := by linarith
  -- the weight expansion `Δ = ⟨v′⟩^{2k}/a² - ⟨v⟩^{2k}`
  have hΔ : b ≠ 0 → (bracket p ^ k) ^ 2 / a ^ 2 - (bracket v ^ k) ^ 2 ≤
      2 ^ k * (5 * k * 6 ^ (k - 1)) * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k)) := by
    intro _
    have hexp := bracket_postVel_rpow_le (by linarith : (1 : ℝ) ≤ k) v w σ hσ
    rw [hdev] at hexp
    have hsq (y : ℝ) (hy : 0 ≤ y) : (y ^ k) ^ 2 = y ^ (2 * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; ring_nf
    rw [hsq _ (bracket_pos p).le, hsq _ (bracket_pos v).le]
    have ha2 : a ^ 2 = c ^ (2 * k) := by rw [ha, hsq _ hc0.le]
    have hc2k : c ^ (2 * k) = (c ^ 2) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; ring_nf
    have ha2' : (1 / 2) ^ k ≤ a ^ 2 := by
      rw [ha2, hc2k]
      refine Real.rpow_le_rpow (by norm_num) ?_ hk0.le
      have := mul_le_mul hc2 hc2 (Real.sqrt_nonneg _) hc0.le
      rw [Real.mul_self_sqrt (by norm_num)] at this
      nlinarith
    have ha2pos : 0 < a ^ 2 := by positivity
    have hX : 0 ≤ bracket v ^ (2 * k - 1) * bracket w ^ (2 * k) :=
      mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
    have hC₅ : 0 ≤ 5 * k * 6 ^ (k - 1) := by positivity
    have hexp' : bracket p ^ (2 * k) ≤ a ^ 2 * bracket v ^ (2 * k) +
        5 * k * 6 ^ (k - 1) * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k)) := by
      rw [ha2]; exact hexp
    have h2k : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hinv : 1 / a ^ 2 ≤ 2 ^ k := by
      rw [div_le_iff₀ ha2pos]
      have := mul_le_mul_of_nonneg_left ha2' (by positivity : (0 : ℝ) ≤ 2 ^ k)
      linarith
    calc bracket p ^ (2 * k) / a ^ 2 - bracket v ^ (2 * k)
        ≤ (a ^ 2 * bracket v ^ (2 * k) +
            5 * k * 6 ^ (k - 1) * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k))) / a ^ 2 -
          bracket v ^ (2 * k) := by gcongr
      _ = 5 * k * 6 ^ (k - 1) * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k)) *
            (1 / a ^ 2) := by field_simp; ring
      _ ≤ 5 * k * 6 ^ (k - 1) * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k)) * 2 ^ k :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg hC₅ hX)
      _ = _ := by ring
  -- the two inputs of `tail_integrand_le`
  have hdiff := h428 v w σ hσ
  rw [hsn] at hdiff
  have hcs := rpow_mul_abs_mul_abs_le (p := (3 + γ) / 2) (x := bracket w ^ k * f w)
    (y := bracket p ^ k * f p) hsn0 hk0
  have hmain := tail_integrand_le (B := r ^ γ * b) (B₁ := r ^ γ * χ r * b)
    (B₂ := r ^ γ * (1 - χ r) * b) (mv := stdMaxwellian 3 v) (mw := stdMaxwellian 3 w)
    (fv := f v) (fw := f w) (fp := f p) (wv := bracket v ^ k) (wp := bracket p ^ k)
    (ww := bracket w ^ k) (a := a) (sk := sn ^ k) (skm := sn ^ (k - (3 + γ) / 2))
    (skp := sn ^ (k + (3 + γ) / 2)) (E₀ := C₄ * sn * bracket v ^ k * bracket w) (ν := ν)
    (by positivity) (by positivity) (by ring) (stdMaxwellian_pos v).le (stdMaxwellian_pos w).le
    ha0 (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _) hν (Real.rpow_nonneg hsn0 _)
    (by rw [show (1 + ν) * sn ^ k * bracket w ^ k + C₄ * sn * bracket v ^ k * bracket w =
      (1 + ν) * sn ^ k * bracket w ^ k + C₄ * sn * bracket v ^ k * bracket w from rfl]
        exact hdiff) hcs
  have herr := tail_error_le (B₂ := r ^ γ * (1 - χ r) * b) (b := b) (s := sn)
    (mv := stdMaxwellian 3 v) (mw := stdMaxwellian 3 w) (fv := f v) (fw := f w) (fp := f p)
    (Δ := (bracket p ^ k) ^ 2 / a ^ 2 - (bracket v ^ k) ^ 2) (v := v) (w := w) (p := p)
    (C₅ := 5 * k * 6 ^ (k - 1)) hγ hγ₁ hk hδ hC₄ (by positivity) hb0 hsn1
    (stdMaxwellian_pos v).le (stdMaxwellian_pos w).le (by positivity)
    (by
      have := tail_kin_le hγ.le hγ₁ hδ hχ v w
      exact mul_le_mul_of_nonneg_right this hb0)
    hΔ (hcμ v) (hcμ w)
  have e1 : tailIntegrand K χ ε k f ((v, w), σ) =
      r ^ γ * (1 - χ r) * b * ((stdMaxwellian 3 w * f v + stdMaxwellian 3 v * f w) *
        (bracket p ^ k * (bracket p ^ k * f p) - bracket v ^ k * (bracket v ^ k * f v))) -
      r ^ γ * χ r * b * (stdMaxwellian 3 w * f v * (bracket v ^ k * (bracket v ^ k * f v))) := by
    unfold tailIntegrand
    rw [hB₂, hB₁, bracket_rpow_two_mul_mul, bracket_rpow_two_mul_mul]
  have e2 : tailSquareTerm K ε k f ((v, w), σ) = r ^ γ * b * stdMaxwellian 3 w *
      ((a * (bracket p ^ k * f p)) ^ 2 - (bracket v ^ k * f v) ^ 2) / 2 := by
    unfold tailSquareTerm; rw [hB]; ring
  have e3 : tailGainTerm K ε k γ ν f ((v, w), σ) = (1 + ν) / 2 * (r ^ γ * b *
      stdMaxwellian 3 v * (sn ^ (k - (3 + γ) / 2) * (bracket w ^ k * f w) ^ 2 +
        sn ^ (k + (3 + γ) / 2) * (bracket p ^ k * f p) ^ 2)) := by
    unfold tailGainTerm; rw [hB]
  have e4 : tailErrorShape K ε k γ f ((v, w), σ) = b *
      (bracket v ^ (2 * k + γ) * f v ^ 2 * bracket w ^ (-4 : ℝ) +
        bracket v ^ (-4 : ℝ) * (bracket w ^ (2 * k + γ) * f w ^ 2) +
        bracket v ^ (-4 : ℝ) * (bracket p ^ (2 * k + γ) * f p ^ 2)) := rfl
  rw [e1, e2, e3, e4]
  have hE₀ : C₄ * sn * bracket v ^ k * bracket w * |bracket p ^ k * f p| =
      C₄ * sn * bracket v ^ k * bracket w * |bracket p ^ k * f p| := rfl
  linarith

/-! ### Finiteness and integrability -/

/-- A function is integrable against a collision measure when its norm times the kernel is
dominated by a function of finite integral against `dv dv⋆ dσ`. -/
theorem integrable_collisionMeasure_of_lintegral_le {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) {F : Z → ℝ} (hF : Measurable F)
    {D : Z → ℝ≥0∞} (hD : ∀ x, ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) * ‖F x‖ₑ ≤ D x)
    (hDf : ∫⁻ x, D x ∂collisionBase ≠ ⊤) : Integrable F J.collisionMeasure := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  change ∫⁻ x, ‖F x‖ₑ ∂(collisionBase.withDensity _) < ⊤
  rw [lintegral_withDensity_eq_lintegral_mul _ (J.measurable_B_comp hk hb (by fun_prop)
    (by fun_prop)).ennreal_ofReal hF.enorm]
  exact lt_of_le_of_lt (lintegral_mono fun x => hD x) hDf.lt_top

variable {K : CollisionKernel 3} {γ : ℝ}

/-- Each of the three kernels `Φ b₁`, `Φ₁ b₁`, `Φ₂ b₁` is at most `|u|^γ b₁(cos θ)`. -/
theorem ofReal_kernel_le_of_kin_le {J : CollisionKernel 3} (ε : ℝ)
    (hJ : ∀ r ≥ 0, J.kin r ≤ r ^ γ) (hang : J.ang = (K.angularTruncation ε).ang) (x : Z) :
    ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2) ≤ ENNReal.ofReal (collisionSpeedPow γ x) *
      ENNReal.ofReal ((K.angularTruncation ε).ang (collisionCos x)) := by
  have h0 : 0 ≤ collisionSpeedPow γ x := Real.rpow_nonneg (norm_nonneg _) _
  rw [← ENNReal.ofReal_mul h0]
  refine ENNReal.ofReal_le_ofReal ?_
  change J.kin _ * J.ang _ ≤ _
  rw [hang]
  exact mul_le_mul_of_nonneg_right (hJ _ (norm_nonneg _))
    ((K.angularTruncation ε).ang_nonneg _)

/-- Weighted moments of a real Schwartz function and of `µ`. -/
theorem lintegral_bracket_mul_ofReal_sq_ne_top (q : ℝ) (f : 𝓢(V, ℝ)) :
    ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (bracket v ^ q * f v ^ 2) ≠ ⊤ := by
  refine ne_of_eq_of_ne (lintegral_congr fun v => ?_)
    (lintegral_bracket_rpow_mul_sq_ne_top (γ + q) f)
  rw [← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc,
    bracket_rpow_mul_rpow]

/-- `∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (bracket v ^ q * |f v|)` is finite. -/
theorem lintegral_bracket_mul_ofReal_abs_ne_top (q : ℝ) (f : 𝓢(V, ℝ)) :
    ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (bracket v ^ q * |f v|) ≠ ⊤ := by
  have hi := ((weightedSchwartzCLM (γ + q) f).integrable (μ := volume)).abs
  refine ne_of_eq_of_ne (lintegral_congr fun v => ?_) hi.lintegral_lt_top.ne
  rw [← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc, bracket_rpow_mul_rpow,
    weightedSchwartzCLM_apply, abs_mul, abs_of_nonneg (bracket_rpow_nonneg _ _)]

/-- `∫⁻ v : V, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (stdMaxwellian 3 v)` is finite. -/
theorem lintegral_bracket_mul_ofReal_stdMaxwellian_ne_top :
    ∫⁻ v : V, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (stdMaxwellian 3 v) ≠ ⊤ := by
  have h := lintegral_bracket_mul_ofReal_abs_ne_top (γ := γ) 0
    (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
  refine ne_of_eq_of_ne (lintegral_congr fun v => ?_) h
  rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one, Real.rpow_zero, one_mul,
    abs_of_nonneg (stdMaxwellian_pos v).le]

section Generic

variable {J : CollisionKernel 3} {ε : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
  (hk : Measurable J.kin) (hb : Measurable K.ang)
  (hJ : ∀ r ≥ 0, J.kin r ≤ r ^ γ) (hang : J.ang = (K.angularTruncation ε).ang)
include hγ hγ₁ hk hb hJ hang

/-- Products `A(v) B(v⋆)` are integrable against the collision measure of `J`. -/
theorem integrable_pair_of_kin_le (hε : ε ∈ Ioc 0 Real.pi) {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) {A B : V → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |A v| ≠ ⊤)
    (hB' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |B v| ≠ ⊤) :
    Integrable (fun x : Z => A x.1.1 * B x.1.2) J.collisionMeasure := by
  have hb₁ := K.measurable_angularTruncation_ang hb ε
  have hJb : Measurable J.ang := hang ▸ hb₁
  refine integrable_collisionMeasure_of_lintegral_le hk hJb
    ((hA.comp (by fun_prop)).mul (hB.comp (by fun_prop)))
    (D := fun x => ENNReal.ofReal (collisionSpeedPow γ x) *
      ENNReal.ofReal ((K.angularTruncation ε).ang (collisionCos x)) * ENNReal.ofReal |A x.1.1| *
        ENNReal.ofReal |B x.1.2|) (fun x => ?_) ?_
  · rw [mul_assoc _ (ENNReal.ofReal |A x.1.1|), ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
      ← ofReal_norm, Real.norm_eq_abs]
    exact mul_le_mul' (ofReal_kernel_le_of_kin_le ε hJ hang x) le_rfl
  · exact lintegral_speed_angular_pair_ne_top hγ hγ₁ hb₁.ennreal_ofReal
      (angularIntegral_angularTruncation_ne_top h hε)
      (continuous_abs.measurable.comp hA).ennreal_ofReal
      (continuous_abs.measurable.comp hB).ennreal_ofReal hA' hB'

/-- Products `A(v) G(v′)` are integrable against the collision measure of `J`
(singular change). -/
theorem integrable_partner_of_kin_le (hε : ε ∈ Ioc 0 Real.pi) {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) {A G : V → ℝ} (hA : Measurable A) (hG : Measurable G)
    (hA' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |A v| ≠ ⊤)
    (hG' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |G v| ≠ ⊤) :
    Integrable (fun x : Z => A x.1.1 * G (postVel x.1.1 x.1.2 x.2)) J.collisionMeasure := by
  have hb₁ := K.measurable_angularTruncation_ang hb ε
  have hJb : Measurable J.ang := hang ▸ hb₁
  refine integrable_collisionMeasure_of_lintegral_le hk hJb
    ((hA.comp (by fun_prop)).mul (hG.comp (by fun_prop)))
    (D := fun x => ENNReal.ofReal (collisionSpeedPow γ x) *
      ENNReal.ofReal ((K.angularTruncation ε).ang (collisionCos x)) * ENNReal.ofReal |A x.1.1| *
        ENNReal.ofReal |G (postVel x.1.1 x.1.2 x.2)|) (fun x => ?_) ?_
  · rw [mul_assoc _ (ENNReal.ofReal |A x.1.1|), ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
      ← ofReal_norm, Real.norm_eq_abs]
    exact mul_le_mul' (ofReal_kernel_le_of_kin_le ε hJ hang x) le_rfl
  · refine lintegral_speed_angular_partner_ne_top hγ hγ₁ hb₁.ennreal_ofReal ?_ ?_
      (continuous_abs.measurable.comp hA).ennreal_ofReal
      (continuous_abs.measurable.comp hG).ennreal_ofReal hA' hG'
    · rw [angularTruncation_ang_one K hε.1, ENNReal.ofReal_zero]
    · exact angularIntegral_partner_angularTruncation_ne_top h hε hγ

/-- Products `A(v⋆) G(v′)` are integrable against the collision measure of `J`
(regular change, forward support). -/
theorem integrable_incoming_of_kin_le (hfwd : IsForwardSupported K) (hε : ε ∈ Ioc 0 Real.pi)
    {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) {A G : V → ℝ} (hA : Measurable A)
    (hG : Measurable G)
    (hA' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |A v| ≠ ⊤)
    (hG' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |G v| ≠ ⊤) :
    Integrable (fun x : Z => A x.1.2 * G (postVel x.1.1 x.1.2 x.2)) J.collisionMeasure := by
  have hb₁ := K.measurable_angularTruncation_ang hb ε
  have hJb : Measurable J.ang := hang ▸ hb₁
  refine integrable_collisionMeasure_of_lintegral_le hk hJb
    ((hA.comp (by fun_prop)).mul (hG.comp (by fun_prop)))
    (D := fun x => ENNReal.ofReal (collisionSpeedPow γ x) *
      ENNReal.ofReal ((K.angularTruncation ε).ang (collisionCos x)) * ENNReal.ofReal |A x.1.2| *
        ENNReal.ofReal |G (postVel x.1.1 x.1.2 x.2)|) (fun x => ?_) ?_
  · rw [mul_assoc _ (ENNReal.ofReal |A x.1.2|), ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
      ← ofReal_norm, Real.norm_eq_abs]
    exact mul_le_mul' (ofReal_kernel_le_of_kin_le ε hJ hang x) le_rfl
  · refine lintegral_speed_angular_incoming_ne_top hγ hγ₁ hb₁.ennreal_ofReal ?_ ?_
      (continuous_abs.measurable.comp hA).ennreal_ofReal
      (continuous_abs.measurable.comp hG).ennreal_ofReal hA' hG'
    · rw [angularTruncation_ang_eq_zero_of_neg hfwd ε ⟨le_rfl, by norm_num⟩, ENNReal.ofReal_zero]
    · -- on the support of `b₁`, `cos θ ≥ 0`, so `cos(θ/2) ≥ 2^{-1/2}`
      have hpos : (0 : ℝ) < Real.sqrt (1 / 2) := Real.sqrt_pos.2 (by norm_num)
      have hle : (fun t => ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) *
          ENNReal.ofReal ((K.angularTruncation ε).ang t)) ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          fun t => ENNReal.ofReal (Real.sqrt (1 / 2) ^ (-γ - 3)) *
            ENNReal.ofReal ((K.angularTruncation ε).ang t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases h0 : (K.angularTruncation ε).ang t = 0
        · simp [h0]
        have ht0 : 0 ≤ t := by
          by_contra hn
          exact h0 (angularTruncation_ang_eq_zero_of_neg hfwd ε ⟨ht.1.le, lt_of_not_ge hn⟩)
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact Real.rpow_le_rpow_of_nonpos hpos (Real.sqrt_le_sqrt (by linarith)) (by linarith)
      have h' := angularIntegral_angularTruncation_ne_top h hε
      unfold angularIntegral at h' ⊢
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_
        (lintegral_mono_ae hle))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (fun ht => h' (by rw [ht, ENNReal.mul_top (by simp [Real.pi_pos])]))

end Generic

/-! ### The error integral, the moment `X` and the coefficient -/

/-- `∫ b₁ (F(v) ρ(v⋆) + ρ(v) F(v⋆) + ρ(v) F(v′)) ≤ (2‖b₁‖ + m′) ‖ρ‖₁ ‖F‖₁`. -/
theorem lintegral_tailErrorShape_le {K : CollisionKernel 3} (hb : Measurable K.ang) {ε k γ : ℝ}
    (hε : 0 < ε) {f : V → ℝ} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (tailErrorShape K ε k γ f x) ∂collisionBase ≤
      (2 * angularIntegral (fun t => ENNReal.ofReal ((K.angularTruncation ε).ang t)) +
        angularIntegral (fun t => ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-(0 : ℝ) - 3)) *
          ENNReal.ofReal ((K.angularTruncation ε).ang t))) *
        (∫⁻ v : V, ENNReal.ofReal (bracket v ^ (-4 : ℝ))) *
        ∫⁻ v, ENNReal.ofReal (bracket v ^ (2 * k + γ) * f v ^ 2) := by
  set b := (K.angularTruncation ε).ang
  have hb₁ : Measurable b := K.measurable_angularTruncation_ang hb ε
  set F : V → ℝ := fun y => bracket y ^ (2 * k + γ) * f y ^ 2
  set ρ : V → ℝ := fun y => bracket y ^ (-4 : ℝ)
  have hF : Measurable F := ((continuous_bracket_rpow _).measurable.mul (hf.pow_const 2))
  have hρ : Measurable ρ := (continuous_bracket_rpow _).measurable
  have hF0 (y : V) : 0 ≤ F y := mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _)
  have hρ0 (y : V) : 0 ≤ ρ y := bracket_rpow_nonneg _ _
  have hsplit (x : Z) : ENNReal.ofReal (tailErrorShape K ε k γ f x) =
      ENNReal.ofReal (b (collisionCos x)) *
          (fun y : V × V => ENNReal.ofReal (F y.1 * ρ y.2 + ρ y.1 * F y.2)) x.1 +
        ENNReal.ofReal (collisionSpeedPow 0 x) * ENNReal.ofReal (b (collisionCos x)) *
          ENNReal.ofReal (ρ x.1.1) * ENNReal.ofReal (F (postVel x.1.1 x.1.2 x.2)) := by
    have h0 := (K.angularTruncation ε).ang_nonneg (collisionCos x)
    simp only [collisionSpeedPow, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul
      (mul_nonneg h0 (hρ0 _)), ← ENNReal.ofReal_add (mul_nonneg h0 (add_nonneg
        (mul_nonneg (hF0 _) (hρ0 _)) (mul_nonneg (hρ0 _) (hF0 _))))
        (mul_nonneg (mul_nonneg h0 (hρ0 _)) (hF0 _))]
    congr 1
    unfold tailErrorShape
    ring
  simp_rw [hsplit]
  have hm₁ : Measurable fun x : Z => ENNReal.ofReal (b (collisionCos x)) *
      (fun y : V × V => ENNReal.ofReal (F y.1 * ρ y.2 + ρ y.1 * F y.2)) x.1 :=
    (hb₁.comp measurable_collisionCos).ennreal_ofReal.mul
      ((((hF.comp measurable_fst).mul (hρ.comp measurable_snd)).add
        ((hρ.comp measurable_fst).mul (hF.comp measurable_snd))).ennreal_ofReal.comp
          measurable_fst)
  rw [lintegral_add_left hm₁]
  have hH : Measurable fun y : V × V => ENNReal.ofReal (F y.1 * ρ y.2 + ρ y.1 * F y.2) :=
    (((hF.comp measurable_fst).mul (hρ.comp measurable_snd)).add
      ((hρ.comp measurable_fst).mul (hF.comp measurable_snd))).ennreal_ofReal
  rw [lintegral_angular_mul_pair hb₁.ennreal_ofReal hH,
    lintegral_angular_mul_postVel_partner hb₁.ennreal_ofReal
      (by change ENNReal.ofReal ((K.angularTruncation ε).ang 1) = 0
          rw [angularTruncation_ang_one K hε, ENNReal.ofReal_zero]) 0 hρ.ennreal_ofReal
      hF.ennreal_ofReal]
  have hpair : ∫⁻ y : V × V, ENNReal.ofReal (F y.1 * ρ y.2 + ρ y.1 * F y.2)
      ∂((volume : Measure V).prod volume) =
      2 * ((∫⁻ v, ENNReal.ofReal (ρ v)) * ∫⁻ v, ENNReal.ofReal (F v)) := by
    have e (y : V × V) : ENNReal.ofReal (F y.1 * ρ y.2 + ρ y.1 * F y.2) =
        ENNReal.ofReal (F y.1) * ENNReal.ofReal (ρ y.2) +
          ENNReal.ofReal (ρ y.1) * ENNReal.ofReal (F y.2) := by
      rw [ENNReal.ofReal_add (mul_nonneg (hF0 _) (hρ0 _)) (mul_nonneg (hρ0 _) (hF0 _)),
        ENNReal.ofReal_mul (hF0 _), ENNReal.ofReal_mul (hρ0 _)]
    simp_rw [e]
    rw [lintegral_add_left (f := fun y : V × V => ENNReal.ofReal (F y.1) * ENNReal.ofReal (ρ y.2))
        ((hF.ennreal_ofReal.comp measurable_fst).mul (hρ.ennreal_ofReal.comp measurable_snd)),
      lintegral_prod_mul hF.ennreal_ofReal.aemeasurable hρ.ennreal_ofReal.aemeasurable,
      lintegral_prod_mul hρ.ennreal_ofReal.aemeasurable hF.ennreal_ofReal.aemeasurable]
    ring
  have hpart : ∫⁻ v, ENNReal.ofReal (ρ v) * ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ (0 : ℝ)) *
      ENNReal.ofReal (F w) = (∫⁻ v, ENNReal.ofReal (ρ v)) * ∫⁻ v, ENNReal.ofReal (F v) := by
    simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [lintegral_mul_const _ hρ.ennreal_ofReal]
  rw [hpair, hpart]
  apply le_of_eq
  ring

/-- `X < ∞` when `∫ ⟨·⟩^γ H² < ∞`. -/
theorem tailMoment_ne_top {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {H : V → ℝ} (hH : Measurable H)
    (hHf : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ * H v ^ 2) ≠ ⊤) : tailMoment γ H ≠ ⊤ := by
  unfold tailMoment
  have hmuF := lintegral_bracket_mul_ofReal_stdMaxwellian_ne_top (γ := γ)
  set I := ∫⁻ w, ENNReal.ofReal (bracket w ^ γ * H w ^ 2)
  have hin (v : V) : ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (H w ^ 2) ≤
      ENNReal.ofReal (2 * bracket v ^ γ) * I := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    have hb := norm_sub_rpow_le_two_mul_bracket hγ hγ₁ v w
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (bracket_rpow_nonneg _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖v - w‖ ^ γ * H w ^ 2 ≤ 2 * (bracket v ^ γ * bracket w ^ γ) * H w ^ 2 :=
          mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _ = 2 * bracket v ^ γ * (bracket w ^ γ * H w ^ 2) := by ring
  have hm2 : Measurable fun v : V => ENNReal.ofReal 2 *
      (ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (stdMaxwellian 3 v)) :=
    ((continuous_bracket_rpow γ).measurable.ennreal_ofReal.mul
      continuous_stdMaxwellian.measurable.ennreal_ofReal).const_mul _
  have hout : ∫⁻ v, ENNReal.ofReal (stdMaxwellian 3 v) *
      (ENNReal.ofReal (2 * bracket v ^ γ) * I) = ENNReal.ofReal 2 *
        (∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (stdMaxwellian 3 v)) * I := by
    calc ∫⁻ v, ENNReal.ofReal (stdMaxwellian 3 v) * (ENNReal.ofReal (2 * bracket v ^ γ) * I)
        = ∫⁻ v, ENNReal.ofReal 2 *
            (ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (stdMaxwellian 3 v)) * I := by
          refine lintegral_congr fun v => ?_
          rw [ENNReal.ofReal_mul (by norm_num)]
          ring
      _ = _ := by rw [lintegral_mul_const _ hm2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ne_top_of_le_ne_top ?_ ((lintegral_mono fun v => mul_le_mul_right (hin v) _).trans
    (le_of_eq hout))
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmuF) hHf

/-- **`X` in Bochner form**: `∫ µ(w) ∫ |v - w|^γ H(v)² = X.toReal`, `X = tailMoment γ H`. -/
theorem integral_eq_tailMoment_toReal {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {H : V → ℝ}
    (hH : Measurable H) (hHf : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ * H v ^ 2) ≠ ⊤) :
    ∫ w, stdMaxwellian 3 w * ∫ v, ‖v - w‖ ^ γ * H v ^ 2 = (tailMoment γ H).toReal := by
  have hmu : Measurable (stdMaxwellian 3) := continuous_stdMaxwellian.measurable
  have hI (w : V) : ∫ v, ‖v - w‖ ^ γ * H v ^ 2 =
      (∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (H v ^ 2)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      (((by fun_prop : Measurable fun v : V => ‖v - w‖ ^ γ).mul
        (hH.pow_const 2)).aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun v => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  have hIf (w : V) : ∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (H v ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.ofReal_ne_top (r := 2 * bracket w ^ γ)) hHf) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v => ?_
    have := norm_sub_rpow_le_two_mul_bracket hγ hγ₁ v w
    have h2w : 0 ≤ 2 * bracket w ^ γ := mul_nonneg zero_le_two (bracket_rpow_nonneg _ _)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul h2w]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖v - w‖ ^ γ * H v ^ 2 ≤ 2 * (bracket v ^ γ * bracket w ^ γ) * H v ^ 2 :=
          mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = 2 * bracket w ^ γ * (bracket v ^ γ * H v ^ 2) := by ring
  simp_rw [hI]
  have hmI : Measurable fun w : V =>
      ∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (H v ^ 2) :=
    ((by fun_prop : Measurable fun p : V × V => ‖p.2 - p.1‖ ^ γ).ennreal_ofReal.mul
      ((hH.pow_const 2).ennreal_ofReal.comp measurable_snd)).lintegral_prod_right'
  have hm : Measurable fun w : V => stdMaxwellian 3 w *
      (∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ) * ENNReal.ofReal (H v ^ 2)).toReal :=
    hmu.mul hmI.ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w =>
    mul_nonneg (stdMaxwellian_pos w).le ENNReal.toReal_nonneg) hm.aestronglyMeasurable]
  unfold tailMoment
  congr 1
  refine lintegral_congr fun w => ?_
  rw [ENNReal.ofReal_mul (stdMaxwellian_pos w).le, ENNReal.ofReal_toReal (hIf w)]
  congr 1
  refine lintegral_congr fun v => ?_
  rw [norm_sub_rev]

/-! ### Integrability of the pairing -/

section Pairing

variable {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
  (hfwd : IsForwardSupported K) (hkm : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
  (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)

include hkin in
/-- For every `r ≥ 0`, `(tailKernel K χ ε).kin r` is bounded above by `r ^ γ`. -/
theorem tailKernel_kin_le (χ : SpeedCutoff) (ε : ℝ) :
    ∀ r ≥ 0, (tailKernel K χ ε).kin r ≤ r ^ γ := fun r hr => by
  change K.kin r * (1 - χ r) ≤ _
  rw [hkin r hr]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hr _) (by linarith [χ.nonneg r])

include hkin in
/-- For every `r ≥ 0`, `(cutoffKernel K χ ε).kin r` is bounded above by `r ^ γ`. -/
theorem cutoffKernel_kin_le (χ : SpeedCutoff) (ε : ℝ) :
    ∀ r ≥ 0, (cutoffKernel K χ ε).kin r ≤ r ^ γ := fun r hr => by
  change K.kin r * χ r ≤ _
  rw [hkin r hr]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hr _) (χ.le_one r)

include hkin in
/-- For every `r ≥ 0`, `(K.angularTruncation ε).kin r` is bounded above by `r ^ γ`. -/
theorem angularTruncation_kin_le (ε : ℝ) :
    ∀ r ≥ 0, (K.angularTruncation ε).kin r ≤ r ^ γ := fun r hr => (hkin r hr).le

/-- The moment conditions for `f²`, `|f|` and `µ` at any polynomial weight. -/
theorem lintegral_bracket_mul_ofReal_abs_sq_ne_top (q : ℝ) (f : 𝓢(V, ℝ)) :
    ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |bracket v ^ q * f v ^ 2| ≠ ⊤ := by
  refine ne_of_eq_of_ne (lintegral_congr fun v => ?_)
    (lintegral_bracket_mul_ofReal_sq_ne_top (γ := γ) q f)
  rw [abs_of_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))]

include h hfwd hkm hkin hγ hγ₁ in
/-- **The tail pairing is a convergent integral**: the integrands of `tailPairing` are
integrable against the collision measures of `Φ₂ b₁` and `Φ₁ b₁`. -/
theorem integrable_tailPairing {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi) (χ : SpeedCutoff) (k : ℝ)
    (f : 𝓢(V, ℝ)) :
    Integrable (fun x : Z => (stdMaxwellian 3 x.1.2 * f x.1.1 + stdMaxwellian 3 x.1.1 * f x.1.2) *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ (2 * k) * f (postVel x.1.1 x.1.2 x.2) -
        bracket x.1.1 ^ (2 * k) * f x.1.1)) (tailKernel K χ ε).collisionMeasure ∧
    Integrable (fun x : Z => stdMaxwellian 3 x.1.2 * f x.1.1 * (bracket x.1.1 ^ (2 * k) * f x.1.1))
      (cutoffKernel K χ ε).collisionMeasure := by
  have hb := h.measurable_ang
  have hmu : Measurable (stdMaxwellian 3) := continuous_stdMaxwellian.measurable
  have hf : Measurable f := f.continuous.measurable
  set W : V → ℝ := fun y => bracket y ^ (2 * k) * f y
  have hW : Measurable W := (continuous_bracket_rpow _).measurable.mul hf
  have hmuF := lintegral_bracket_mul_ofReal_stdMaxwellian_ne_top (γ := γ)
  have hmuF' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |stdMaxwellian 3 v| ≠ ⊤ :=
    ne_of_eq_of_ne (lintegral_congr fun v => by rw [abs_of_nonneg (stdMaxwellian_pos v).le])
      hmuF
  have hf2 : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |f v ^ 2| ≠ ⊤ :=
    ne_of_eq_of_ne (lintegral_congr fun v => by rw [Real.rpow_zero, one_mul])
      (lintegral_bracket_mul_ofReal_abs_sq_ne_top (γ := γ) 0 f)
  have hW2e (v : V) : W v ^ 2 = bracket v ^ (4 * k) * f v ^ 2 := by
    simp only [W, mul_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
    congr 2; push_cast; ring
  have hW2 : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |W v ^ 2| ≠ ⊤ :=
    ne_of_eq_of_ne (lintegral_congr fun v => by rw [hW2e])
      (lintegral_bracket_mul_ofReal_abs_sq_ne_top (γ := γ) (4 * k) f)
  have hfWe (v : V) : f v * W v = bracket v ^ (2 * k) * f v ^ 2 := by simp only [W]; ring
  have hfW : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |f v * W v| ≠ ⊤ :=
    ne_of_eq_of_ne (lintegral_congr fun v => by rw [hfWe])
      (lintegral_bracket_mul_ofReal_abs_sq_ne_top (γ := γ) (2 * k) f)
  have hf1 : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |f v| ≠ ⊤ :=
    ne_of_eq_of_ne (lintegral_congr fun v => by rw [Real.rpow_zero, one_mul])
      (lintegral_bracket_mul_ofReal_abs_ne_top (γ := γ) 0 f)
  have hmuW : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |stdMaxwellian 3 v * W v| ≠
      ⊤ := by
    refine ne_top_of_le_ne_top (lintegral_bracket_mul_ofReal_abs_ne_top (γ := γ) (2 * k) f)
      (lintegral_mono fun v => mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    simp only [W, abs_mul, abs_of_nonneg (stdMaxwellian_pos v).le,
      abs_of_nonneg (bracket_rpow_nonneg v (2 * k))]
    exact mul_le_of_le_one_left (mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _))
      (stdMaxwellian_le_one v)
  have hJ₂k := measurable_tailKernel_kin χ ε hkm
  have hJ₁k := measurable_cutoffKernel_kin χ ε hkm
  -- the four products in the `Φ₂ b₁` integrand
  have hpair₂ := fun {A B : V → ℝ} (hA : Measurable A) (hB : Measurable B) hA' hB' =>
    integrable_pair_of_kin_le (J := tailKernel K χ ε) hγ hγ₁ hJ₂k hb
      (tailKernel_kin_le hkin χ ε) rfl hε h hA hB hA' hB'
  have T3 := hpair₂ (hf.mul hW) hmu hfW hmuF'
  have T4 := hpair₂ (hmu.mul hW) hf hmuW hf1
  have T1a := hpair₂ (hf.pow_const 2) hmu hf2 hmuF'
  have T1b := integrable_incoming_of_kin_le (J := tailKernel K χ ε) hγ hγ₁ hJ₂k hb
    (tailKernel_kin_le hkin χ ε) rfl hfwd hε h hmu (hW.pow_const 2) hmuF' hW2
  have T2a := hpair₂ hmu (hf.pow_const 2) hmuF' hf2
  have T2b := integrable_partner_of_kin_le (J := tailKernel K χ ε) hγ hγ₁ hJ₂k hb
    (tailKernel_kin_le hkin χ ε) rfl hε h hmu (hW.pow_const 2) hmuF' hW2
  have hp : Measurable fun x : Z => postVel x.1.1 x.1.2 x.2 := by unfold postVel; fun_prop
  have T1 : Integrable (fun x : Z => stdMaxwellian 3 x.1.2 * f x.1.1 *
      W (postVel x.1.1 x.1.2 x.2)) (tailKernel K χ ε).collisionMeasure := by
    refine (T1a.add T1b).mono' (((hmu.comp (by fun_prop)).mul (hf.comp (by fun_prop))).mul
      (hW.comp hp)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hm := (stdMaxwellian_pos x.1.2).le
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hm, mul_assoc]
    have := mul_le_mul_of_nonneg_left
      (abs_mul_abs_le_half_sq_add (f x.1.1) (W (postVel x.1.1 x.1.2 x.2))) hm
    have h1 := mul_nonneg hm (sq_nonneg (f x.1.1))
    have h2 := mul_nonneg hm (sq_nonneg (W (postVel x.1.1 x.1.2 x.2)))
    linarith
  have T2 : Integrable (fun x : Z => stdMaxwellian 3 x.1.1 * f x.1.2 *
      W (postVel x.1.1 x.1.2 x.2)) (tailKernel K χ ε).collisionMeasure := by
    refine (T2a.add T2b).mono' (((hmu.comp (by fun_prop)).mul (hf.comp (by fun_prop))).mul
      (hW.comp hp)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hm := (stdMaxwellian_pos x.1.1).le
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hm, mul_assoc]
    have := mul_le_mul_of_nonneg_left
      (abs_mul_abs_le_half_sq_add (f x.1.2) (W (postVel x.1.1 x.1.2 x.2))) hm
    have h1 := mul_nonneg hm (sq_nonneg (f x.1.2))
    have h2 := mul_nonneg hm (sq_nonneg (W (postVel x.1.1 x.1.2 x.2)))
    linarith
  have T4' : Integrable (fun x : Z => stdMaxwellian 3 x.1.1 * f x.1.2 * W x.1.1)
      (tailKernel K χ ε).collisionMeasure :=
    T4.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  have T3' : Integrable (fun x : Z => stdMaxwellian 3 x.1.2 * f x.1.1 * W x.1.1)
      (tailKernel K χ ε).collisionMeasure :=
    T3.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)
  refine ⟨((T1.add T2).sub (T3'.add T4')).congr (ae_of_all _ fun x => ?_), ?_⟩
  · simp only [Pi.add_apply, Pi.sub_apply, W]
    ring
  · exact (integrable_pair_of_kin_le (J := cutoffKernel K χ ε) hγ hγ₁ hJ₁k hb
      (cutoffKernel_kin_le hkin χ ε) rfl hε h (hf.mul hW) hmu hfW hmuF').congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply, W]; ring)

include h hfwd hkm hkin hγ hγ₁ in
/-- **The square term**: `∫ ½ B µ⋆ ((a H′)² - H²) = -½ L X`, the identity (3.16) of
`Coercivity/WeightedMoment` at the angular cutoff `ε`. -/
theorem integral_tailSquareTerm {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi) {k : ℝ}
    (hk : 3 + γ ≤ 2 * k) (f : 𝓢(V, ℝ)) :
    Integrable (tailSquareTerm K ε k f) collisionBase ∧
    ∫ x, tailSquareTerm K ε k f x ∂collisionBase =
      -(2 * Real.pi * ∫ t in Ioo (-1 : ℝ) 1, (K.angularTruncation ε).ang t *
        (1 - commutatorCosine (2 * k - 3 - γ) t)) / 2 *
        ∫ w : V, stdMaxwellian 3 w * ∫ v : V, ‖v - w‖ ^ γ * (bracket v ^ k * f v) ^ 2 := by
  have hb := h.measurable_ang
  have hb₁ := K.measurable_angularTruncation_ang hb ε
  have hmu : Measurable (stdMaxwellian 3) := continuous_stdMaxwellian.measurable
  have hf : Measurable f := f.continuous.measurable
  set H : V → ℝ := fun y => bracket y ^ k * f y
  have hH : Measurable H := (continuous_bracket_rpow _).measurable.mul hf
  have hfwdJ : IsForwardSupported (K.angularTruncation ε) := by
    intro θ hθ
    change Boltzmann.angularTruncation (fun _ t => K.ang t) ε 0 (Real.cos θ) = 0
    unfold Boltzmann.angularTruncation
    split_ifs
    · exact hfwd θ hθ
    · rfl
  have hbi : IntegrableOn (K.angularTruncation ε).ang (Ioo (-1 : ℝ) 1) := by
    have hm := angularIntegral_angularTruncation_ne_top h hε
    unfold angularIntegral at hm
    have hfin : ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((K.angularTruncation ε).ang t) ≠ ⊤ :=
      fun ht => hm (by rw [ht, ENNReal.mul_top (by simp [Real.pi_pos])])
    refine ⟨hb₁.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_eq_of_lt (lintegral_congr fun t => ?_) hfin.lt_top
    rw [Real.enorm_eq_ofReal ((K.angularTruncation ε).ang_nonneg t)]
  have hmuF := lintegral_bracket_mul_ofReal_stdMaxwellian_ne_top (γ := γ)
  have hmuF' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |stdMaxwellian 3 v| ≠ ⊤ :=
    ne_of_eq_of_ne (lintegral_congr fun v => by rw [abs_of_nonneg (stdMaxwellian_pos v).le])
      hmuF
  have hH2e (v : V) : H v ^ 2 = bracket v ^ (2 * k) * f v ^ 2 := by
    simp only [H, mul_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
    congr 2; push_cast; ring
  have hH2 : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal |H v ^ 2| ≠ ⊤ :=
    ne_of_eq_of_ne (lintegral_congr fun v => by rw [hH2e])
      (lintegral_bracket_mul_ofReal_abs_sq_ne_top (γ := γ) (2 * k) f)
  have hJk : Measurable (K.angularTruncation ε).kin := hkm
  have hI := integrable_pair_of_kin_le (J := K.angularTruncation ε) hγ hγ₁ hJk hb
    (angularTruncation_kin_le hkin ε) rfl hε h (hH.pow_const 2) hmu hH2 hmuF'
  have hGi := integrable_incoming_of_kin_le (J := K.angularTruncation ε) hγ hγ₁ hJk hb
    (angularTruncation_kin_le hkin ε) rfl hfwd hε h hmu (hH.pow_const 2) hmuF' hH2
  have hp : Measurable fun x : Z => postVel x.1.1 x.1.2 x.2 := by unfold postVel; fun_prop
  have hG : Integrable (fun x : Z => stdMaxwellian 3 x.1.2 *
      (commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
        H (postVel x.1.1 x.1.2 x.2)) ^ 2) (K.angularTruncation ε).collisionMeasure := by
    have hmeas : Measurable fun x : Z => stdMaxwellian 3 x.1.2 *
        (commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
          H (postVel x.1.1 x.1.2 x.2)) ^ 2 :=
      (hmu.comp (measurable_snd.comp measurable_fst)).mul
        ((((measurable_commutatorCosine k).comp measurable_collisionCos).mul
          (hH.comp hp)).pow_const 2)
    refine hGi.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have ha := abs_commutatorCosine_le_one (by linarith : 0 ≤ k)
      (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖)
    have hm := (stdMaxwellian_pos x.1.2).le
    rw [Real.norm_of_nonneg (by positivity), mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ hm
    have : (commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (commutatorCosine k
        (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖))]
    exact mul_le_of_le_one_left (sq_nonneg _) this
  have hI' : Integrable (fun x : Z => stdMaxwellian 3 x.1.2 * H x.1.1 ^ 2)
      (K.angularTruncation ε).collisionMeasure :=
    hI.congr (ae_of_all _ fun x => by ring)
  have hWM := integral_weighted_square_difference_eq (J := K.angularTruncation ε) (γ := γ)
    (k := k) hJk hb₁ hfwdJ hkin hbi (by linarith) (F := stdMaxwellian 3) (u := H)
    (fun v => (stdMaxwellian_pos v).le) hH hG hI'
  rw [integral_collisionMeasure _ hJk hb₁] at hWM
  have e : (fun x => tailSquareTerm K ε k f x) = fun x =>
      (1 / 2 : ℝ) * ((K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 •
        (stdMaxwellian 3 x.1.2 *
          ((commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
            H (postVel x.1.1 x.1.2 x.2)) ^ 2 - H x.1.1 ^ 2))) := by
    funext x
    unfold tailSquareTerm
    simp only [smul_eq_mul, H, collisionCos]
    ring
  have hint : Integrable (fun x : Z => stdMaxwellian 3 x.1.2 *
      ((commutatorCosine k (⟪x.1.1 - x.1.2, (x.2 : V)⟫ / ‖x.1.1 - x.1.2‖) *
        H (postVel x.1.1 x.1.2 x.2)) ^ 2 - H x.1.1 ^ 2))
      (K.angularTruncation ε).collisionMeasure :=
    (hG.sub hI').congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
  rw [integrable_collisionMeasure_iff _ hJk hb₁] at hint
  refine ⟨?_, ?_⟩
  · show Integrable (fun x => tailSquareTerm K ε k f x) _
    rw [e]; exact hint.const_mul _
  · rw [e, integral_const_mul, hWM]
    ring

omit hfwd hkm hγ hγ₁ in
include h in
/-- If `ε ∈ Ioc 0 Real.pi`, then `K.angularTruncation ε` is integrable on `.ang` with respect to
`Ioo (-1 : ℝ) 1`. -/
theorem integrableOn_angularTruncation_ang {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi) :
    IntegrableOn (K.angularTruncation ε).ang (Ioo (-1 : ℝ) 1) := by
  have hb₁ := K.measurable_angularTruncation_ang h.measurable_ang ε
  have hm := angularIntegral_angularTruncation_ne_top h hε
  unfold angularIntegral at hm
  have hfin : ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((K.angularTruncation ε).ang t) ≠ ⊤ :=
    fun ht => hm (by rw [ht, ENNReal.mul_top (by simp [Real.pi_pos])])
  refine ⟨hb₁.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_eq_of_lt (lintegral_congr fun t => ?_) hfin.lt_top
  rw [Real.enorm_eq_ofReal ((K.angularTruncation ε).ang_nonneg t)]

omit hfwd hkm hγ hγ₁ in
include h in
/-- `tailCoefficient = ½ L - (1 + ν) M`, `L = 2π ∫ b₁ (1 - cos^{2k-3-γ}(θ/2))`,
`M = 2π ∫ b₁ sin^{k-p}(θ/2)`. -/
theorem tailCoefficient_eq {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi) {k ν : ℝ}
    (hk : 3 + γ ≤ 2 * k) :
    tailCoefficient K ε k γ ν =
      (2 * Real.pi * ∫ t in Ioo (-1 : ℝ) 1, (K.angularTruncation ε).ang t *
        (1 - commutatorCosine (2 * k - 3 - γ) t)) / 2 -
      (1 + ν) * (tailGainMoment K ε (k - (3 + γ) / 2)).toReal := by
  have hbi := integrableOn_angularTruncation_ang h hε
  have hsh : Measurable sinHalf := by unfold sinHalf; fun_prop
  have hb₁ := K.measurable_angularTruncation_ang h.measurable_ang ε
  have hp : 0 ≤ k - (3 + γ) / 2 := by linarith
  have hshb (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 ≤ sinHalf t ^ (k - (3 + γ) / 2) ∧
      sinHalf t ^ (k - (3 + γ) / 2) ≤ 1 :=
    ⟨Real.rpow_nonneg (sinHalf_nonneg t) _,
      Real.rpow_le_one (sinHalf_nonneg t) (sinHalf_le_one ht.1.le) hp⟩
  have hI₁ : IntegrableOn (fun t => (K.angularTruncation ε).ang t *
      (1 - commutatorCosine (2 * k - 3 - γ) t)) (Ioo (-1 : ℝ) 1) := by
    refine hbi.mul_of_top_left ?_
    refine memLp_top_of_bound ((measurable_const.sub
      (measurable_commutatorCosine _)).aestronglyMeasurable) 1 (ae_of_all _ fun t => ?_)
    have h1 := abs_commutatorCosine_le_one (by linarith : 0 ≤ 2 * k - 3 - γ) t
    have h0 : 0 ≤ commutatorCosine (2 * k - 3 - γ) t := by
      unfold commutatorCosine
      exact Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.arccos_nonneg t,
        Real.pi_pos], by linarith [Real.arccos_le_pi t]⟩) _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(abs_le.1 h1).2]
  have hI₂ : IntegrableOn (fun t => (K.angularTruncation ε).ang t *
      sinHalf t ^ (k - (3 + γ) / 2)) (Ioo (-1 : ℝ) 1) := by
    refine Integrable.mono' hbi ((hb₁.mul (hsh.pow_const _)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h0 := (K.angularTruncation ε).ang_nonneg t
    rw [Real.norm_of_nonneg (mul_nonneg h0 (hshb t ht).1)]
    exact mul_le_of_le_one_right h0 (hshb t ht).2
  have hM : (tailGainMoment K ε (k - (3 + γ) / 2)).toReal =
      2 * Real.pi * ∫ t in Ioo (-1 : ℝ) 1, (K.angularTruncation ε).ang t *
        sinHalf t ^ (k - (3 + γ) / 2) := by
    unfold tailGainMoment angularIntegral
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      integral_eq_lintegral_of_nonneg_ae ?_ hI₂.aestronglyMeasurable]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg ((K.angularTruncation ε).ang_nonneg t) (hshb t ht).1
  rw [hM]
  unfold tailCoefficient
  have e : (fun t => (K.angularTruncation ε).ang t * (1 - commutatorCosine (2 * k - 3 - γ) t -
      2 * (1 + ν) * sinHalf t ^ (k - (3 + γ) / 2))) = fun t =>
      (K.angularTruncation ε).ang t * (1 - commutatorCosine (2 * k - 3 - γ) t) -
        (2 * (1 + ν)) * ((K.angularTruncation ε).ang t * sinHalf t ^ (k - (3 + γ) / 2)) := by
    funext t; ring
  rw [e, integral_sub hI₁ (hI₂.const_mul _), integral_const_mul]
  ring

end Pairing

/-! ### Proposition 4.7 -/

/-- **AMSY Proposition 4.7** (the weighted tail part `-B₁`). There is `c > 0` (from
`∫ µ⋆ |u|^γ ≥ c ⟨v⟩^γ`) such that for `k ≥ 4`, `0 < ν ≤ 1`, `0 < ε ≤ π` with
`tailCoefficient K ε k γ ν > 0`, there is `δ₀ > 0` with, for every `δ ∈ (0, δ₀]`, every speed
cutoff `χ = 1` on `[δ, δ⁻¹]` and every real Schwartz `h`,

  `⟨L_{Φ₂,b₁} h - Q⁻_{Φ₁,b₁}(µ, h), h ⟨v⟩^{2k}⟩ ≤ -(c/2) tailCoefficient ‖⟨v⟩^{k+γ/2} h‖²`.

Weaker hypotheses than the paper's (`k > 4 + (3+γ)/2`); the positivity of the coefficient,
asserted by the paper for every `ν ≤ 1`, is a hypothesis (it needs `ν` small). -/
theorem exists_tailPairing_le {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hkm : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k ν ε : ℝ}, 4 ≤ k → 0 < ν → ν ≤ 1 → ε ∈ Ioc 0 Real.pi →
      0 < tailCoefficient K ε k γ ν → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ χ : SpeedCutoff, (∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) → ∀ f : 𝓢(V, ℝ),
          tailPairing K χ ε k f ≤
            -(c / 2 * tailCoefficient K ε k γ ν) * ∫ v, bracket v ^ (2 * k + γ) * f v ^ 2 := by
  obtain ⟨c, hc, hkin'⟩ := exists_integral_kinetic_perturbation_sq_ge hγ.le
  refine ⟨c, hc, fun {k ν ε} hk hν hν₁ hε hcoef => ?_⟩
  have hb := h.measurable_ang
  have hb₁ := K.measurable_angularTruncation_ang hb ε
  have h428 := abs_bracket_postVel_rpow_sub_le (d := 3) (by linarith : (1 : ℝ) ≤ k) hν hν₁
  obtain ⟨C₄, hC₄, h428⟩ := h428
  have hcμ := exists_stdMaxwellian_mul_bracket_rpow_le (2 * k + 2 * γ)
  obtain ⟨cμ, hcμ0, hcμ⟩ := hcμ
  set cE := (2 ^ (k + 1) * (5 * k * 6 ^ (k - 1)) + 2 * C₄ + 4) * cμ with hcE
  have hcE0 : 0 ≤ cE := by positivity
  set mE : ℝ≥0∞ := (2 * angularIntegral (fun t => ENNReal.ofReal ((K.angularTruncation ε).ang t)) +
    angularIntegral (fun t => ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-(0 : ℝ) - 3)) *
      ENNReal.ofReal ((K.angularTruncation ε).ang t))) *
    ∫⁻ v : V, ENNReal.ofReal (bracket v ^ (-4 : ℝ)) with hmE
  have hmE_ne : mE ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by norm_num) (angularIntegral_angularTruncation_ne_top h hε),
      angularIntegral_partner_angularTruncation_ne_top h hε le_rfl⟩)
    lintegral_bracket_rpow_neg_four_ne_top
  set CE := cE * mE.toReal with hCE
  have hCE0 : 0 ≤ CE := mul_nonneg hcE0 ENNReal.toReal_nonneg
  set T := tailCoefficient K ε k γ ν
  have hq : 0 < c / 2 * T / (CE + 1) := by positivity
  refine ⟨(c / 2 * T / (CE + 1)) ^ (1 / γ), Real.rpow_pos_of_pos hq _,
    fun δ hδ hδ₀ χ hχ f => ?_⟩
  -- the choice of `δ`
  have hδγ : δ ^ γ * CE ≤ c / 2 * T := by
    have h1 : δ ^ γ ≤ c / 2 * T / (CE + 1) := by
      calc δ ^ γ ≤ ((c / 2 * T / (CE + 1)) ^ (1 / γ)) ^ γ :=
            Real.rpow_le_rpow hδ.le hδ₀ hγ.le
        _ = c / 2 * T / (CE + 1) := by
            rw [← Real.rpow_mul hq.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
    calc δ ^ γ * CE ≤ c / 2 * T / (CE + 1) * CE := mul_le_mul_of_nonneg_right h1 hCE0
      _ ≤ c / 2 * T := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg (le_of_lt (by positivity : 0 < c / 2 * T)) hCE0]
  -- notation
  have hmu : Measurable (stdMaxwellian 3) := continuous_stdMaxwellian.measurable
  have hf : Measurable f := f.continuous.measurable
  have hsh : Measurable sinHalf := by unfold sinHalf; fun_prop
  have hp : Measurable fun x : Z => postVel x.1.1 x.1.2 x.2 := by unfold postVel; fun_prop
  set H : V → ℝ := fun y => bracket y ^ k * f y with hHdef
  have hH : Measurable H := (continuous_bracket_rpow _).measurable.mul hf
  have hH2e (v : V) : H v ^ 2 = bracket v ^ (2 * k) * f v ^ 2 := by
    simp only [H, mul_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
    congr 2; push_cast; ring
  set Y := ∫ v, bracket v ^ (2 * k + γ) * f v ^ 2
  set YE := ∫⁻ v, ENNReal.ofReal (bracket v ^ (2 * k + γ) * f v ^ 2)
  have hYE : YE ≠ ⊤ := lintegral_bracket_rpow_mul_sq_ne_top _ f
  have hY : Y = YE.toReal := integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun v => mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _))
    (((continuous_bracket_rpow _).measurable.mul (hf.pow_const 2)).aestronglyMeasurable)
  have hY0 : 0 ≤ Y := integral_nonneg fun v => mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _)
  -- the moment `X`
  have hHf : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ * H v ^ 2) ≠ ⊤ :=
    ne_of_eq_of_ne (lintegral_congr fun v => by
      rw [hH2e, ← mul_assoc, bracket_rpow_mul_rpow, add_comm γ]) hYE
  have hX := integral_eq_tailMoment_toReal hγ.le hγ₁ hH hHf
  set X' := ∫ w : V, stdMaxwellian 3 w * ∫ v : V, ‖v - w‖ ^ γ * H v ^ 2
  have hXc : c * Y ≤ X' := by
    have hY' : ∫ v, bracket v ^ γ * H v ^ 2 = Y := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only
      rw [hH2e, ← mul_assoc, bracket_rpow_mul_rpow, add_comm γ]
    have hHi : Integrable (fun v => bracket v ^ γ * H v ^ 2) := by
      refine (((weightedSchwartzCLM (2 * k + γ) (SchwartzMap.smulLeftCLM ℝ f f)).integrable
        (μ := volume))).congr (ae_of_all _ fun v => ?_)
      simp only [weightedSchwartzCLM_apply,
        SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]
      rw [hH2e, show bracket v ^ γ * (bracket v ^ (2 * k) * f v ^ 2) =
        bracket v ^ (2 * k + γ) * f v ^ 2 by rw [← mul_assoc, bracket_rpow_mul_rpow, add_comm γ]]
      ring
    have := hkin' (g := fun _ => 0) (u := H) measurable_const hH
      (by simp) hHi
    simp only [abs_zero, mul_zero, integral_zero, sub_zero, add_zero] at this
    rwa [hY'] at this
  -- the pairing as an integral against `dv dv⋆ dσ`
  have hint := integrable_tailPairing h hfwd hkm hkin hγ.le hγ₁ hε χ k f
  obtain ⟨hP, hQ⟩ := hint
  have hJ₂k := measurable_tailKernel_kin χ ε hkm
  have hJ₁k := measurable_cutoffKernel_kin χ ε hkm
  have hPb := (integrable_collisionMeasure_iff _ hJ₂k hb₁).1 hP
  have hQb := (integrable_collisionMeasure_iff _ hJ₁k hb₁).1 hQ
  have hpair : tailPairing K χ ε k f = ∫ x, tailIntegrand K χ ε k f x ∂collisionBase := by
    unfold tailPairing
    rw [integral_collisionMeasure _ hJ₂k hb₁, integral_collisionMeasure _ hJ₁k hb₁,
      ← integral_sub hPb hQb]
    rfl
  have hLi : Integrable (tailIntegrand K χ ε k f) collisionBase := hPb.sub hQb
  -- the square term
  have hsq := integral_tailSquareTerm h hfwd hkm hkin hγ.le hγ₁ hε (k := k) (by linarith) f
  obtain ⟨hSi, hSeq⟩ := hsq
  -- the gain and error terms
  set gainErr : Z → ℝ := fun x => tailGainTerm K ε k γ ν f x + δ ^ γ * cE *
    tailErrorShape K ε k γ f x
  have hge0 (x : Z) : 0 ≤ gainErr x := by
    have hB0 := (K.angularTruncation ε).B_nonneg (x.1.1 - x.1.2) x.2
    have hb0 := (K.angularTruncation ε).ang_nonneg (collisionCos x)
    refine add_nonneg ?_ ?_
    · unfold tailGainTerm
      have := sinHalf_nonneg (collisionCos x)
      have := (stdMaxwellian_pos x.1.1).le
      positivity
    · unfold tailErrorShape
      have h1 (y : V) := bracket_rpow_nonneg y (2 * k + γ)
      have h2 (y : V) := bracket_rpow_nonneg y (-4 : ℝ)
      have := h1 x.1.1; have := h1 x.1.2; have := h1 (postVel x.1.1 x.1.2 x.2)
      have := h2 x.1.1; have := h2 x.1.2
      positivity
  have hBm : Measurable fun x : Z => (K.angularTruncation ε).B (x.1.1 - x.1.2) x.2 :=
    (K.angularTruncation ε).measurable_B_comp hkm hb₁ (by fun_prop) (by fun_prop)
  have hgm : Measurable (tailGainTerm K ε k γ ν f) := by
    unfold tailGainTerm
    exact measurable_const.mul ((hBm.mul (hmu.comp (by fun_prop))).mul
      ((((hsh.comp measurable_collisionCos).pow_const _).mul ((hH.comp (by fun_prop)).pow_const
        2)).add (((hsh.comp measurable_collisionCos).pow_const _).mul
          ((hH.comp hp).pow_const 2))))
  have hem : Measurable (tailErrorShape K ε k γ f) := by
    unfold tailErrorShape
    have hFm : Measurable fun y : V => bracket y ^ (2 * k + γ) * f y ^ 2 :=
      (continuous_bracket_rpow _).measurable.mul (hf.pow_const 2)
    have hρm : Measurable fun y : V => bracket y ^ (-4 : ℝ) :=
      (continuous_bracket_rpow _).measurable
    exact (hb₁.comp measurable_collisionCos).mul
      ((((hFm.comp (by fun_prop)).mul (hρm.comp (by fun_prop))).add
        ((hρm.comp (by fun_prop)).mul (hFm.comp (by fun_prop)))).add
          ((hρm.comp (by fun_prop)).mul (hFm.comp hp)))
  have hgem : Measurable gainErr := hgm.add (measurable_const.mul hem)
  -- the lintegral of the gain and error terms
  have hgain := lintegral_tail_gain_eq (k := k) (p := (3 + γ) / 2) hb hkin hε.1 rfl hH
  have hgainL : ∫⁻ x, ENNReal.ofReal (tailGainTerm K ε k γ ν f x) ∂collisionBase =
      ENNReal.ofReal ((1 + ν) / 2) * (2 * tailGainMoment K ε (k - (3 + γ) / 2) *
        tailMoment γ H) := by
    rw [← hgain, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    unfold tailGainTerm
    rw [← ENNReal.ofReal_mul (by linarith)]
  have herrL := lintegral_tailErrorShape_le (k := k) (γ := γ) hb hε.1 hf
  have hLsum : ∫⁻ x, ENNReal.ofReal (gainErr x) ∂collisionBase ≤
      ENNReal.ofReal ((1 + ν) / 2) * (2 * tailGainMoment K ε (k - (3 + γ) / 2) *
        tailMoment γ H) + ENNReal.ofReal (δ ^ γ * cE) * (mE * YE) := by
    have e (x : Z) : ENNReal.ofReal (gainErr x) = ENNReal.ofReal (tailGainTerm K ε k γ ν f x) +
        ENNReal.ofReal (δ ^ γ * cE) * ENNReal.ofReal (tailErrorShape K ε k γ f x) := by
      have h0 : 0 ≤ tailErrorShape K ε k γ f x := by
        have := hge0 x
        unfold tailErrorShape
        have h1 (y : V) := bracket_rpow_nonneg y (2 * k + γ)
        have h2 (y : V) := bracket_rpow_nonneg y (-4 : ℝ)
        have := h1 x.1.1; have := h1 x.1.2; have := h1 (postVel x.1.1 x.1.2 x.2)
        have := h2 x.1.1; have := h2 x.1.2
        have := (K.angularTruncation ε).ang_nonneg (collisionCos x)
        positivity
      have hg0 : 0 ≤ tailGainTerm K ε k γ ν f x := by
        have := hge0 x
        have h3 : 0 ≤ δ ^ γ * cE * tailErrorShape K ε k γ f x :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) hcE0) h0
        unfold tailGainTerm
        have := sinHalf_nonneg (collisionCos x)
        have := (stdMaxwellian_pos x.1.1).le
        have := (K.angularTruncation ε).B_nonneg (x.1.1 - x.1.2) x.2
        positivity
      simp only [gainErr]
      rw [ENNReal.ofReal_add hg0 (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) hcE0) h0),
        ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hδ.le _) hcE0)]
    simp_rw [e]
    rw [lintegral_add_left hgm.ennreal_ofReal, lintegral_const_mul _ hem.ennreal_ofReal, hgainL]
    gcongr
  have hLfin : ∫⁻ x, ENNReal.ofReal (gainErr x) ∂collisionBase ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by
        unfold tailGainMoment
        exact ne_top_of_le_ne_top (angularIntegral_angularTruncation_ne_top h hε)
          (by
            unfold angularIntegral
            refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) _
            have h0 := (K.angularTruncation ε).ang_nonneg t
            exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right h0
              (Real.rpow_le_one (sinHalf_nonneg t) (sinHalf_le_one ht.1.le)
                (by linarith)))))) (tailMoment_ne_top hγ.le hγ₁ hH hHf)),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hmE_ne hYE)⟩) hLsum
  have hgi : Integrable gainErr collisionBase :=
    ⟨hgem.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hge0)).2
      hLfin.lt_top⟩
  -- the pointwise inequality, integrated
  have hpt (x : Z) : tailIntegrand K χ ε k f x ≤ tailSquareTerm K ε k f x + gainErr x := by
    have := tailIntegrand_le (ε := ε) hfwd hkin hγ hγ₁ hk hν.le hδ hχ hC₄ h428 hcμ f x
    simp only [gainErr]
    linarith
  have hmono : ∫ x, tailIntegrand K χ ε k f x ∂collisionBase ≤
      ∫ x, (tailSquareTerm K ε k f x + gainErr x) ∂collisionBase :=
    integral_mono hLi (hSi.add hgi) hpt
  rw [integral_add hSi hgi] at hmono
  have hgeq : ∫ x, gainErr x ∂collisionBase =
      (∫⁻ x, ENNReal.ofReal (gainErr x) ∂collisionBase).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hge0) hgem.aestronglyMeasurable
  have hM_ne : tailGainMoment K ε (k - (3 + γ) / 2) ≠ ⊤ := by
    unfold tailGainMoment
    refine ne_top_of_le_ne_top (angularIntegral_angularTruncation_ne_top h hε) ?_
    unfold angularIntegral
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) _
    have h0 := (K.angularTruncation ε).ang_nonneg t
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right h0
      (Real.rpow_le_one (sinHalf_nonneg t) (sinHalf_le_one ht.1.le) (by linarith)))
  have hX_ne := tailMoment_ne_top hγ.le hγ₁ hH hHf
  have hgle : ∫ x, gainErr x ∂collisionBase ≤
      (1 + ν) * (tailGainMoment K ε (k - (3 + γ) / 2)).toReal * (tailMoment γ H).toReal +
        δ ^ γ * CE * Y := by
    rw [hgeq]
    have hfin : ENNReal.ofReal ((1 + ν) / 2) * (2 * tailGainMoment K ε (k - (3 + γ) / 2) *
        tailMoment γ H) + ENNReal.ofReal (δ ^ γ * cE) * (mE * YE) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM_ne) hX_ne),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hmE_ne hYE)⟩
    refine (ENNReal.toReal_mono hfin hLsum).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hM_ne) hX_ne))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hmE_ne hYE)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hδ.le _) hcE0), ← hY, hCE]
    norm_num
    ring
  have hcoefeq := tailCoefficient_eq (γ := γ) h hε (k := k) (ν := ν) (by linarith)
  rw [← hX] at hgle
  have hTX : T * (c * Y) ≤ T * X' := mul_le_mul_of_nonneg_left hXc hcoef.le
  have hδY : δ ^ γ * CE * Y ≤ c / 2 * T * Y := mul_le_mul_of_nonneg_right hδγ hY0
  rw [hpair]
  change ∫ x, tailIntegrand K χ ε k f x ∂collisionBase ≤ -(c / 2 * T) * Y
  set L := 2 * Real.pi * ∫ t in Ioo (-1 : ℝ) 1, (K.angularTruncation ε).ang t *
    (1 - commutatorCosine (2 * k - 3 - γ) t)
  set M := (tailGainMoment K ε (k - (3 + γ) / 2)).toReal
  have hSeq' : ∫ x, tailSquareTerm K ε k f x ∂collisionBase = -L / 2 * X' := hSeq
  have hT : T = L / 2 - (1 + ν) * M := hcoefeq
  have hid : -L / 2 * X' + (1 + ν) * M * X' = -(T * X') := by rw [hT]; ring
  have hgoal : -(T * X') + δ ^ γ * CE * Y ≤ -(c / 2 * T) * Y := by nlinarith
  linarith

end KineticTheory.Boltzmann.AMSY

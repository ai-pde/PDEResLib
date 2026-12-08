import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.BobylevFormula.KineticFactor
import PDEResearchLib.KineticTheory.Foundations.Hydrodynamics

/-!
# Bobylev's formula for Maxwellian kernels

For a Maxwellian collision kernel (`Φ ≡ 1`, `B(z, σ) = b(⟪ẑ, σ⟫)`), **Bobylev's formula**
(A. V. Bobylev, *Dokl. Akad. Nauk SSSR* 225 (1975), (5); Alexandre–Desvillettes–Villani–Wennberg,
ARMA 152 (2000), (41) and the loss term) expresses the Fourier transform of `Q(f, g)` through
`f̂, ĝ`:

  `⟨Q(f, g), e_ξ⟩ = ∫_{S^{d−1}} b(⟪ξ̂, σ⟫) (f̂(ξ⁻) ĝ(ξ⁺) − f̂(0) ĝ(ξ)) dσ`,

`e_ξ(v) = e^{−2πi⟪v, ξ⟫}`, `ξ^± = (ξ ± |ξ|σ)/2` (`postVel ξ 0 σ`, `postVelStar ξ 0 σ`). With
Mathlib's normalisation `𝓕f(ξ) = ∫ e^{−2πi⟪v, ξ⟫} f(v) dv` the formula has the same shape as with
Bobylev's `∫ e^{−i⟪k, v⟫} f(v) dv`, since `ξ ↦ ξ^±` is positively homogeneous.

## Main statements

* `Cutoff.weakCollision_fourierChar_eq_of_kin_eq_one`: the formula under Grad's cutoff, for
  `f, g ∈ L¹` and every `ξ` (including `ξ = 0`, where both sides vanish:
  `Cutoff.weakCollision_fourierChar_zero`);
* `tendsto_integral_angularTruncation_fourier_of_kin_eq_one`: **non-cutoff kernels** (finite
  momentum transfer): the right-hand sides of the angular truncations `b 1_{θ > ε}` converge, as
  `ε → 0⁺`, to the weak form `weakCollision K f g e_ξ` (cancellation form); the version with
  `f, g ∈ L¹₂` is `tendsto_integral_angularTruncation_fourier_of_hasFiniteMoments`
  (Bobylev 1975, (13));
* `weakCollision_fourierChar_eq_of_kin_eq_one`: whenever the right-hand side converges absolutely
  as a single `σ`-integral (e.g. for `s < 1/2`), it *is* the non-cutoff weak form;
* `Cutoff.weakCollision_self_fourierChar_eq_of_kin_eq_one`: Bobylev's quadratic formula (5)
  (`d = 3`, `Q(f, f)`), for provenance.

## Hypotheses compared with the sources

* Bobylev 1975 states (5) for `Q(f, f)`, `d = 3`, formally; ADVW (41) for the gain term, `d = 3`,
  forward-supported `b`. Ours: bilinear `Q(f, g)`, every `d`, no forward support, `b` not assumed
  measurable (Grad's cutoff gives the measurability on each sphere that the proof uses), `f, g ∈ L¹`
  for the cutoff formula — weaker in every respect. A Maxwellian kernel `Φ ≡ c` is covered by
  absorbing `c` into `b`.
* Non-cutoff: finite momentum transfer (ADVW (10)) and the moment hypothesis of the truncation
  theorem `tendsto_weakCollision_angularTruncation` (weight `(1 + |z|⁻¹) w(z)`, `w` the kernel's
  remainder weight), implied by `f, g ∈ L¹₂` (Bobylev's own minimal restriction (13), `∫ f₀|v|²`),
  and, for kernels with an angular tail bound of order `s < 1` (`d ≥ 2`), by integrability of
  `f(v⋆) g(v)(|v − v⋆| + |v − v⋆|^{2s})` (`NonCutoff.HasAngularTailBound.remainderWeight_le`), e.g.
  `f, g ∈ L¹_{max(1, 2s)}`.
-/

open MeasureTheory Metric Filter Topology FourierTransform ComplexConjugate
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- If `f` is integrable and `g` is integrable, then `(fun p : Vel d × Vel d => ((f p.2 * g p.1 :
ℝ) : ℂ) * (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ))` is integrable with respect to `(volume : Measure (Vel
d)).prod volume`. -/
private theorem integrable_prod_mul_fourierChar {f g : Vel d → ℝ} (hf : Integrable f)
    (hg : Integrable g) (a b : Vel d) :
    Integrable (fun p : Vel d × Vel d =>
      ((f p.2 * g p.1 : ℝ) : ℂ) * (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ))
      ((volume : Measure (Vel d)).prod volume) := by
  have h1 := ((hg.mul_prod hf).ofReal (𝕜 := ℂ))
  refine (h1.mul_bdd (g := fun p : Vel d × Vel d => (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun p => (Circle.norm_coe _).le)).congr (ae_of_all _ fun p => ?_)
  simp only
  rw [mul_comm (g p.1)]
  rfl

/-- `∫∫ f(v⋆) g(v) e^{−2πi(⟪v, a⟫ + ⟪v⋆, b⟫)} = ĝ(a) f̂(b)`. -/
private theorem integral_prod_mul_fourierChar {f g : Vel d → ℝ} (hf : Integrable f)
    (hg : Integrable g) (a b : Vel d) :
    ∫ p : Vel d × Vel d, ((f p.2 * g p.1 : ℝ) : ℂ) * (𝐞 (-(⟪p.1, a⟫ + ⟪p.2, b⟫)) : ℂ)
      ∂((volume : Measure (Vel d)).prod volume) =
      𝓕 (fun v => (g v : ℂ)) a * 𝓕 (fun v => (f v : ℂ)) b := by
  rw [integral_prod _ (integrable_prod_mul_fourierChar hf hg a b),
    ← PDEResLib.integral_integral_fourierChar_mul_mul]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  push_cast
  ring

/-- **Bobylev's formula** for Maxwellian kernels under Grad's cutoff (Bobylev 1975, (5);
ADVW 2000, (41) plus the loss term): for `Φ ≡ 1`, `f, g ∈ L¹` and every `ξ`,
`⟨Q(f, g), e_ξ⟩ = ∫ b(⟪ξ̂, σ⟫) (f̂(ξ⁻) ĝ(ξ⁺) − f̂(0) ĝ(ξ)) dσ`. Bilinear, every dimension, no
forward support and no measurability of `b` (weaker than both sources). -/
theorem Cutoff.weakCollision_fourierChar_eq_of_kin_eq_one {K : CollisionKernel d}
    (hK : Cutoff.IsGradCutoff K) (hΦ : ∀ r, K.kin r = 1) {f g : Vel d → ℝ} (hf : Integrable f)
    (hg : Integrable g) (ξ : Vel d) :
    Cutoff.weakCollision K f g (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)) =
      ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (𝓕 (fun v => (f v : ℂ)) (postVelStar ξ 0 σ) * 𝓕 (fun v => (g v : ℂ)) (postVel ξ 0 σ) -
          𝓕 (fun v => (f v : ℂ)) 0 * 𝓕 (fun v => (g v : ℂ)) ξ) ∂(sphereMeasure d) := by
  have hfg : Integrable (fun p : Vel d × Vel d => f p.2 * g p.1 * K.kin ‖p.1 - p.2‖)
      ((volume : Measure (Vel d)).prod volume) := by
    simp only [hΦ, mul_one]
    exact (hg.mul_prod hf).congr (ae_of_all _ fun p => mul_comm _ _)
  rw [Cutoff.weakCollision_fourierChar_eq_integral_sphere hK hfg]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [hΦ, mul_one]
  congr 1
  have h : ∀ p : Vel d × Vel d, ((f p.2 * g p.1 : ℝ) : ℂ) *
      ((𝐞 (-(⟪p.1, postVel ξ 0 σ⟫ + ⟪p.2, postVelStar ξ 0 σ⟫)) : ℂ) - 𝐞 (-⟪p.1, ξ⟫)) =
      ((f p.2 * g p.1 : ℝ) : ℂ) *
        (𝐞 (-(⟪p.1, postVel ξ 0 σ⟫ + ⟪p.2, postVelStar ξ 0 σ⟫)) : ℂ) -
      ((f p.2 * g p.1 : ℝ) : ℂ) * (𝐞 (-(⟪p.1, ξ⟫ + ⟪p.2, 0⟫)) : ℂ) := fun p => by
    rw [inner_zero_right, add_zero, mul_sub]
  rw [integral_congr_ae (ae_of_all _ h), integral_sub (integrable_prod_mul_fourierChar hf hg _ _)
    (integrable_prod_mul_fourierChar hf hg _ _), integral_prod_mul_fourierChar hf hg,
    integral_prod_mul_fourierChar hf hg]
  ring

/-- The Maxwellian Bobylev identity tested against a Fourier-invertible
function. This is the Fourier pairing used in AMUXY JFA (2012), (2.21). -/
theorem Cutoff.weakCollision_conj_eq_integral_fourier_of_kin_eq_one {K : CollisionKernel d}
    (hK : Cutoff.IsGradCutoff K) (hb : Measurable K.ang) (hkin : ∀ r, K.kin r = 1)
    {g h : Vel d → ℝ} (hg : Integrable g) (hh : Integrable h)
    {f : Vel d → ℂ} (hf : Integrable f) (hFf : Integrable (𝓕 f)) (hfc : Continuous f) :
    Cutoff.weakCollision K g h (fun v => conj (f v)) =
      ∫ ξ : Vel d, conj (𝓕 f ξ) * ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (𝓕 (fun v => (g v : ℂ)) (postVelStar ξ 0 σ) *
            𝓕 (fun v => (h v : ℂ)) (postVel ξ 0 σ) -
          𝓕 (fun v => (g v : ℂ)) 0 * 𝓕 (fun v => (h v : ℂ)) ξ) ∂sphereMeasure d := by
  have hprod : Integrable (fun p : Vel d × Vel d => g p.2 * h p.1 * K.kin ‖p.1 - p.2‖)
      ((volume : Measure (Vel d)).prod volume) := by
    simp only [hkin, mul_one]
    exact (hh.mul_prod hg).congr (ae_of_all _ fun p => mul_comm _ _)
  have hk : AEStronglyMeasurable (fun z : Vel d => K.kin ‖z‖) := by
    simp only [hkin]
    exact aestronglyMeasurable_const
  rw [Cutoff.weakCollision_conj_eq_integral_weakCollision_fourierChar K g h
    (hK.integrable_B_mul_mul hb hk hg.1 hh.1 hprod) hf hFf hfc]
  simp only [Cutoff.weakCollision_fourierChar_eq_of_kin_eq_one hK hkin hg hh]

/-- At `ξ = 0` both sides of Bobylev's formula vanish (conservation of mass): the right-hand side
of `Cutoff.weakCollision_fourierChar_eq_of_kin_eq_one` is `0` for every kernel and every `f, g`. -/
theorem integral_fourier_postVelStar_zero_mul_sub_eq_zero (K : CollisionKernel d)
    (f g : Vel d → ℝ) :
    ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪(0 : Vel d), σ⟫ / ‖(0 : Vel d)‖) •
      (𝓕 (fun v => (f v : ℂ)) (postVelStar 0 0 σ) * 𝓕 (fun v => (g v : ℂ)) (postVel 0 0 σ) -
        𝓕 (fun v => (f v : ℂ)) 0 * 𝓕 (fun v => (g v : ℂ)) 0) ∂(sphereMeasure d) = 0 := by
  simp [postVel, postVelStar]

/-- `⟨Q(f, g), e_0⟩ = ⟨Q(f, g), 1⟩ = 0` (conservation of mass, the case `ξ = 0`). -/
theorem Cutoff.weakCollision_fourierChar_zero (K : CollisionKernel d) (f g : Vel d → ℝ) :
    Cutoff.weakCollision K f g (fun v => (𝐞 (-⟪v, (0 : Vel d)⟫) : ℂ)) = 0 := by
  simp [Cutoff.weakCollision]

/-- **Bobylev's quadratic formula** (Bobylev 1975, (5)): for Maxwell molecules in `d = 3` under
Grad's cutoff and `f ∈ L¹`, `⟨Q(f, f), e_ξ⟩ = ∫ b(⟪ξ̂, σ⟫)(f̂(ξ⁺) f̂(ξ⁻) − f̂(0) f̂(ξ)) dσ`. Bobylev
states it formally; here `f ∈ L¹` and `b` integrable (Grad's cutoff) suffice. -/
theorem Cutoff.weakCollision_self_fourierChar_eq_of_kin_eq_one {K : CollisionKernel 3}
    (hK : Cutoff.IsGradCutoff K) (hΦ : ∀ r, K.kin r = 1) {f : Vel 3 → ℝ} (hf : Integrable f)
    (ξ : Vel 3) :
    Cutoff.weakCollision K f f (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)) =
      ∫ σ : sphere (0 : Vel 3) 1, K.ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (𝓕 (fun v => (f v : ℂ)) (postVel ξ 0 σ) * 𝓕 (fun v => (f v : ℂ)) (postVelStar ξ 0 σ) -
          𝓕 (fun v => (f v : ℂ)) 0 * 𝓕 (fun v => (f v : ℂ)) ξ) ∂(sphereMeasure 3) := by
  rw [Cutoff.weakCollision_fourierChar_eq_of_kin_eq_one hK hΦ hf hf]
  simp only [mul_comm (𝓕 (fun v => (f v : ℂ)) (postVelStar ξ 0 _))]

/-! ### Non-cutoff kernels -/

section NonCutoff

variable {K : CollisionKernel d} {f g : Vel d → ℝ}

/-- If `∀ r, K.kin r = 1`, then `K.kin` is measurable. -/
private theorem measurable_kin_of_eq_one (hΦ : ∀ r, K.kin r = 1) : Measurable K.kin := by
  rw [show K.kin = fun _ => 1 from funext hΦ]
  exact measurable_const

/-- **Bobylev's formula for non-cutoff Maxwellian kernels** as the limit of angular truncations
(Bobylev 1975, (4) and §3; AMUXY 2010 ARMA (2.1.3): "justified as a limit process of cutoff
cross-sections"): under finite momentum transfer (ADVW (10)), `f, g ∈ L¹` and the moment hypothesis
of the truncation theorem, `∫ b 1_{θ>ε}(⟪ξ̂, σ⟫)(f̂(ξ⁻) ĝ(ξ⁺) − f̂(0) ĝ(ξ)) dσ → ⟨Q(f, g), e_ξ⟩`
as `ε → 0⁺`, the limit being the weak form in cancellation form. -/
theorem tendsto_integral_angularTruncation_fourier_of_kin_eq_one
    (hK : HasFiniteMomentumTransfer K) (hΦ : ∀ r, K.kin r = 1) (hf : Integrable f)
    (hg : Integrable g)
    (hfg : Integrable (fun p : Vel d × Vel d =>
      f p.2 * g p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2)))) (ξ : Vel d) :
    Tendsto (fun ε => ∫ σ : sphere (0 : Vel d) 1, (K.angularTruncation ε).ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (𝓕 (fun v => (f v : ℂ)) (postVelStar ξ 0 σ) * 𝓕 (fun v => (g v : ℂ)) (postVel ξ 0 σ) -
          𝓕 (fun v => (f v : ℂ)) 0 * 𝓕 (fun v => (g v : ℂ)) ξ) ∂(sphereMeasure d))
      (𝓝[>] 0) (𝓝 (weakCollision K f g (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)))) := by
  refine (tendsto_weakCollision_angularTruncation hK (measurable_kin_of_eq_one hΦ)
    hf.aemeasurable hg.aemeasurable (PDEResLib.differentiable_fourierChar_neg_inner ξ)
    (fun v => (Circle.norm_coe _).le) (PDEResLib.norm_fderiv_fourierChar_neg_inner_le ξ)
    (PDEResLib.lipschitzWith_fderiv_fourierChar_neg_inner ξ) hfg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact Cutoff.weakCollision_fourierChar_eq_of_kin_eq_one
    (K.isGradCutoff_angularTruncation hK hε) hΦ hf hg ξ

/-- The truncation limit for `f, g ∈ L¹₂` (`HasFiniteMoments`, i.e. `(1 + |v|²) f ∈ L¹`): exactly
Bobylev's minimal restriction (Bobylev 1975, (13)). -/
theorem tendsto_integral_angularTruncation_fourier_of_hasFiniteMoments
    (hK : HasFiniteMomentumTransfer K) (hΦ : ∀ r, K.kin r = 1) (hf : HasFiniteMoments f)
    (hg : HasFiniteMoments g) (ξ : Vel d) :
    Tendsto (fun ε => ∫ σ : sphere (0 : Vel d) 1, (K.angularTruncation ε).ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (𝓕 (fun v => (f v : ℂ)) (postVelStar ξ 0 σ) * 𝓕 (fun v => (g v : ℂ)) (postVel ξ 0 σ) -
          𝓕 (fun v => (f v : ℂ)) 0 * 𝓕 (fun v => (g v : ℂ)) ξ) ∂(sphereMeasure d))
      (𝓝[>] 0) (𝓝 (weakCollision K f g (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)))) := by
  refine (tendsto_weakCollision_angularTruncation_of_integrable_kin_mul hK
    (measurable_kin_of_eq_one hΦ) hf.integrable.aemeasurable hg.integrable.aemeasurable
    (PDEResLib.differentiable_fourierChar_neg_inner ξ) (fun v => (Circle.norm_coe _).le)
    (PDEResLib.norm_fderiv_fourierChar_neg_inner_le ξ)
    (PDEResLib.lipschitzWith_fderiv_fourierChar_neg_inner ξ) ?_).congr' ?_
  · have h4 := (hg.norm.mul_prod hf.norm).const_mul 4
    refine h4.mono' (by
      simp only [hΦ]
      exact ((hf.integrable.aemeasurable.comp_snd.mul hg.integrable.aemeasurable.comp_fst).mul
        (Continuous.aemeasurable (by fun_prop))).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    set a := ‖p.1‖
    set b := ‖p.2‖
    set r := ‖p.1 - p.2‖
    have hv : r + r ^ 2 ≤ 4 * ((1 + a ^ 2) * (1 + b ^ 2)) := by
      have h1 : r ≤ a + b := norm_sub_le p.1 p.2
      have h2 : r ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        nlinarith [norm_nonneg (p.1 - p.2), sq_nonneg (a - b)]
      nlinarith [sq_nonneg (r - 1), mul_nonneg (sq_nonneg a) (sq_nonneg b)]
    simp only [hΦ, one_mul, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ r + r ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + a ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + b ^ 2)]
    calc |f p.2| * |g p.1| * (r + r ^ 2)
        ≤ |f p.2| * |g p.1| * (4 * ((1 + a ^ 2) * (1 + b ^ 2))) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 4 * ((1 + a ^ 2) * |g p.1| * ((1 + b ^ 2) * |f p.2|)) := by ring
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Cutoff.weakCollision_fourierChar_eq_of_kin_eq_one
      (K.isGradCutoff_angularTruncation hK hε) hΦ hf.integrable hg.integrable ξ

/-- `ξ⁻ = 0` and `ξ⁺ = ξ` in the grazing direction `σ = ξ̂`. -/
private theorem postVelStar_zero_eq_zero_of_le {ξ σ : Vel d} (hσ : ‖σ‖ = 1)
    (h : 1 ≤ ⟪ξ, σ⟫ / ‖ξ‖) : postVelStar ξ 0 σ = 0 ∧ postVel ξ 0 σ = ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · norm_num at h
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have heq : ⟪ξ, σ⟫ = ‖ξ‖ := by
    have h1 := real_inner_le_norm ξ σ
    rw [hσ, mul_one] at h1
    rw [le_div_iff₀ hn, one_mul] at h
    linarith
  have h0 : postVelStar ξ 0 σ = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_postVelStar_zero_sq ξ hσ, heq, sub_self,
      mul_zero, zero_div]
  refine ⟨h0, ?_⟩
  have := postVel_add_postVelStar ξ 0 σ
  rwa [h0, add_zero, add_zero] at this

/-- **Bobylev's formula without cutoff, as one absolutely convergent integral**: if
`σ ↦ b(⟪ξ̂, σ⟫)(f̂(ξ⁻) ĝ(ξ⁺) − f̂(0) ĝ(ξ))` is integrable (expected for kernels of order
`s < 1/2` and `f, g ∈ L¹₁`, since the bracket is `O(θ)`; not proved here), then it integrates to
the non-cutoff weak form `⟨Q(f, g), e_ξ⟩`. In general (`s ≥ 1/2`) the integrand is not
integrable and the formula holds only as the truncation limit. -/
theorem weakCollision_fourierChar_eq_of_kin_eq_one (hK : HasFiniteMomentumTransfer K)
    (hΦ : ∀ r, K.kin r = 1) (hf : Integrable f) (hg : Integrable g)
    (hfg : Integrable (fun p : Vel d × Vel d =>
      f p.2 * g p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2)))) (ξ : Vel d)
    (hint : Integrable (fun σ : sphere (0 : Vel d) 1 => K.ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (𝓕 (fun v => (f v : ℂ)) (postVelStar ξ 0 σ) * 𝓕 (fun v => (g v : ℂ)) (postVel ξ 0 σ) -
          𝓕 (fun v => (f v : ℂ)) 0 * 𝓕 (fun v => (g v : ℂ)) ξ)) (sphereMeasure d)) :
    weakCollision K f g (fun v => (𝐞 (-⟪v, ξ⟫) : ℂ)) =
      ∫ σ : sphere (0 : Vel d) 1, K.ang (⟪ξ, σ⟫ / ‖ξ‖) •
        (𝓕 (fun v => (f v : ℂ)) (postVelStar ξ 0 σ) * 𝓕 (fun v => (g v : ℂ)) (postVel ξ 0 σ) -
          𝓕 (fun v => (f v : ℂ)) 0 * 𝓕 (fun v => (g v : ℂ)) ξ) ∂(sphereMeasure d) := by
  set F : sphere (0 : Vel d) 1 → ℂ := fun σ =>
    𝓕 (fun v => (f v : ℂ)) (postVelStar ξ 0 σ) * 𝓕 (fun v => (g v : ℂ)) (postVel ξ 0 σ) -
      𝓕 (fun v => (f v : ℂ)) 0 * 𝓕 (fun v => (g v : ℂ)) ξ with hF
  have hcf : Continuous (𝓕 (fun v => (f v : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf.ofReal
  have hcg : Continuous (𝓕 (fun v => (g v : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg.ofReal
  have hFc : Continuous F := by
    simp only [hF]
    fun_prop
  refine tendsto_nhds_unique (tendsto_integral_angularTruncation_fourier_of_kin_eq_one hK hΦ hf hg
    hfg ξ) (tendsto_integral_filter_of_dominated_convergence (fun σ => ‖K.ang (⟪ξ, σ⟫ / ‖ξ‖) • F σ‖)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ae_of_all _ fun σ => ?_)
      hint.norm (ae_of_all _ fun σ => ?_))
  · exact ((K.measurable_angularTruncation_ang hK.measurable_ang ε).comp
      ((continuous_const.inner continuous_subtype_val).measurable.div_const _)).aestronglyMeasurable
      |>.smul hFc.aestronglyMeasurable
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg ((K.angularTruncation ε).ang_nonneg _),
      Real.norm_of_nonneg (K.ang_nonneg _)]
    exact mul_le_mul_of_nonneg_right (K.angularTruncation_ang_le ε _) (norm_nonneg _)
  · rcases lt_or_ge (⟪ξ, σ⟫ / ‖ξ‖) 1 with h | h
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [K.eventually_angularTruncation_ang_eq h] with ε hε
        rw [hε])
    · obtain ⟨h0, h1⟩ := postVelStar_zero_eq_zero_of_le (norm_eq_of_mem_sphere σ) h
      simp only [h0, h1, sub_self, smul_zero]
      exact tendsto_const_nhds

end NonCutoff

end KineticTheory.Boltzmann

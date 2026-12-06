import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.SourceRepresentation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Eigenbasis
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SourceRepresentation

/-!
# The high Fourier modes of `L(µ)_D` are uniformly small (repair of AMSY Lemma 4.1)

AMSY Lemma 4.1 needs, besides the compactness in velocity of each Fourier mode, that the high
modes of a sequence `hₙ` with `hₙ`, `L(µ)_D hₙ` bounded are uniformly small. The paper takes this
from Bouchut's Proposition 1.1, which does not apply (the source `Λ hₙ` is not in `L²`). Here it
comes from Bouchut's Theorem 1.3 (sources `g₀ + ∑ⱼ ∂_{vⱼ} gⱼ`) after a velocity cutoff, plus the
weighted spectral gap for the velocity tails:

* `χ_R f` solves the mode equation in divergence form (`SourceRepresentation`), and its velocity
  regularity `∫ |η|^{2s} |𝓕(χ_R f)|²` is bounded by `HΛ` on the form domain
  (`formCoercive_of_dissipative`), the cutoff staying in the form domain with a uniform bound
  (`exists_cutoffL2_mem_domain`). Theorem 1.3 at one mode (`b = 1`) gives
  `|n|^{2s/(2+s)} ‖χ_R f‖² ≤ C_R (‖f‖² + ‖(Lₙ - K) f‖²)`;
* the tail `(1 - χ_R) f` lives in `|v| > R + 1`, where
  `∫ ⟨v⟩^{γ+2s} |f|² ≤ C (‖T f‖² + ‖f‖²)` (`exists_lintegral_bracket_rpow_le`, `γ + 2s > 0`)
  gives `‖(1 - χ_R) f‖² ≤ (R + 1)^{-(γ+2s)} C' (‖f‖² + ‖(Lₙ - K) f‖²)`.

Choosing first `R`, then the frequency threshold, gives the uniform smallness
(`exists_norm_sq_le_of_le_norm_waveVector`): for every `δ > 0` there is `N` with
`‖f‖² ≤ δ (‖f‖² + ‖(Lₙ - K) f‖²)` on every mode `|n| ≥ N`. This replaces the paper's `x`-regularity
(no Sobolev exponent in `x` is claimed; compactness is all Lemma 4.1 needs).

## Main results

* `norm_sub_cutoffL2_sq_le`: the velocity tails on the form domain.
* `exists_norm_sq_le_of_le_norm_waveVector`: the high modes are uniformly small.
-/

open Filter Topology MeasureTheory Set PDEResLib Metric
open scoped InnerProductSpace ENNReal NNReal FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open KineticTheory.AveragingLemma

section HighModes

/-- `‖χ_R x‖ ≤ ‖x‖`. -/
theorem norm_cutoffL2_apply_le (R : ℕ) (x : GaussianVelocitySpace 3) : ‖cutoffL2 R x‖ ≤ ‖x‖ :=
  ((cutoffL2 R).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _)
    (C0Semigroup.norm_mulL2_le _ _ (fun v => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cutoff_le_one R v) zero_le_one))

/-- `‖x - χ_R x‖² ≤ ∫_{|v| > R + 1} |x|²`. -/
theorem enorm_sub_cutoffL2_sq_le (R : ℕ) (x : GaussianVelocitySpace 3) :
    ‖x - cutoffL2 R x‖ₑ ^ 2 ≤
      ∫⁻ v, (closedBall (0 : Vel 3) ((R : ℝ) + 1))ᶜ.indicator (fun v => ‖x v‖ₑ ^ 2) v := by
  rw [← lintegral_enorm_sq_eq_enorm_sq]
  refine lintegral_mono_ae ?_
  filter_upwards [Lp.coeFn_sub x (cutoffL2 R x), coeFn_cutoffL2 R x] with v h1 h2
  rw [h1, Pi.sub_apply, h2]
  by_cases hv : v ∈ closedBall (0 : Vel 3) ((R : ℝ) + 1)
  · rw [cutoff_eq_one_of_le (mem_closedBall_zero_iff.1 hv)]
    simp
  · rw [indicator_of_mem (mem_compl hv)]
    have h0 := Landau.cutoff_nonneg R v
    have h1 := Landau.cutoff_le_one R v
    have he : x v - (Landau.cutoff R v : ℂ) * x v = ((1 - Landau.cutoff R v : ℝ) : ℂ) * x v := by
      push_cast; ring
    rw [he, enorm_mul]
    refine pow_le_pow_left₀ bot_le (mul_le_of_le_one_left bot_le ?_) 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ENNReal.ofReal_le_one, abs_le]
    constructor <;> linarith

variable {K : CollisionKernel 3} {χ : SpeedCutoff} {ε : ℝ} {γ s a c : ℝ} {C : ℝ≥0}

/-- **The velocity tails on the form domain**: with `CW` the constant of the weighted spectral
gap, `‖g - χ_R g‖² ≤ (R + 1)^{-(γ+2s)} CW (‖T g‖² + ‖g‖²)`. -/
theorem norm_sub_cutoffL2_sq_le {CW : ℝ≥0∞} (hCW : CW ≠ ⊤)
    (hW : ∀ g : (coreCollisionDifferenceOp K).domain,
      ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2 * s)) *
          ‖((g : GaussianVelocitySpace 3) : Vel 3 → ℂ) v‖ₑ ^ 2 ≤
        CW * (‖coreCollisionDifferenceOp K g‖ₑ ^ 2 + ‖(g : GaussianVelocitySpace 3)‖ₑ ^ 2))
    (hγ : 0 ≤ γ + 2 * s) (R : ℕ) (g : (coreCollisionDifferenceOp K).domain) :
    ‖(g : GaussianVelocitySpace 3) - cutoffL2 R g‖ ^ 2 ≤ (((R : ℝ) + 1) ^ (γ + 2 * s))⁻¹ *
      (CW.toReal * (‖coreCollisionDifferenceOp K g‖ ^ 2 +
        ‖(g : GaussianVelocitySpace 3)‖ ^ 2)) := by
  have hR : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hRp : 0 < ((R : ℝ) + 1) ^ (γ + 2 * s) := Real.rpow_pos_of_pos hR _
  have h1 := (enorm_sub_cutoffL2_sq_le R g).trans
    ((lintegral_compl_closedBall_le hγ hR (g : GaussianVelocitySpace 3)).trans
      (mul_le_mul_right (hW g) _))
  have hsq (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal x ^ 2 = ENNReal.ofReal (x ^ 2) :=
    (ENNReal.ofReal_pow hx 2).symm
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, hsq _ (norm_nonneg _), hsq _ (norm_nonneg _),
    hsq _ (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_toReal hCW, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_inv_of_pos hRp, ← ENNReal.ofReal_mul (inv_nonneg.2 hRp.le)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- The form is controlled by the graph norm: `re ⟪y, x⟫ = -t² - re ⟪A x, x⟫` gives
`t² ≤ (1 + ‖A‖) (‖x‖² + ‖y‖²)`. -/
private theorem sq_le_of_re_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {y x : E} {A : E →L[ℂ] E} {t : ℝ} (h : RCLike.re ⟪y, x⟫_ℂ = -t ^ 2 - RCLike.re ⟪A x, x⟫_ℂ) :
    t ^ 2 ≤ (1 + ‖A‖) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : |RCLike.re ⟪y, x⟫_ℂ| ≤ ‖y‖ * ‖x‖ :=
    (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : |RCLike.re ⟪A x, x⟫_ℂ| ≤ ‖A‖ * ‖x‖ ^ 2 :=
    (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)))
  nlinarith [abs_le.1 h1, abs_le.1 h2, sq_nonneg (‖y‖ - ‖x‖), norm_nonneg A, norm_nonneg x,
    norm_nonneg y, mul_nonneg (norm_nonneg A) (sq_nonneg ‖y‖)]

/-- `re ⟪A z, z⟫ ≤ ‖A‖ ‖x‖²` when `‖z‖ ≤ ‖x‖`. -/
private theorem re_inner_apply_self_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) {x z : E} (hz : ‖z‖ ≤ ‖x‖) : RCLike.re ⟪A z, z⟫_ℂ ≤ ‖A‖ * ‖x‖ ^ 2 :=
  (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
    calc ‖A z‖ * ‖z‖ ≤ (‖A‖ * ‖x‖) * ‖x‖ := mul_le_mul ((A.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) hz (norm_nonneg _) (by positivity)
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring))

/-- Bouchut's Theorem 1.3 at one mode (`b = 1`), in real numbers. -/
private theorem mode_estimate_real {k : Vel 3} {h₀ g₀ : GaussianVelocitySpace 3}
    {g : Fin 3 → GaussianVelocitySpace 3} {s : ℝ}
    (heq : IsStationaryDivSourceTransportMode k h₀ g₀ g) (hs : 0 ≤ s) (hk : 1 ≤ ‖k‖) {V G : ℝ}
    (hV0 : 0 ≤ V) (hV : velocityFrequencyEnergy s ⇑(𝓕 h₀ : GaussianVelocitySpace 3) ≤
      ENNReal.ofReal V) (hG : ‖g₀‖ ^ 2 + ∑ j, ‖g j‖ ^ 2 ≤ G) :
    ‖k‖ ^ (2 * (s / (2 + s))) * ‖h₀‖ ^ 2 ≤ 9216 * (V + G) := by
  have hmode := heq.spatialFrequencyEnergy_le hs (by rw [← NNReal.coe_le_coe]; simpa using hk)
    (b := 1) one_ne_zero
  simp only [ENNReal.coe_one, ENNReal.one_rpow, inv_one, one_mul, one_pow] at hmode
  have hS : ‖g₀‖ₑ ^ 2 + ∑ j, ‖g j‖ₑ ^ 2 = ENNReal.ofReal (‖g₀‖ ^ 2 + ∑ j, ‖g j‖ ^ 2) := by
    rw [ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
    simp only [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hG0 : 0 ≤ ‖g₀‖ ^ 2 + ∑ j, ‖g j‖ ^ 2 := by positivity
  rw [add_assoc, hS] at hmode
  have h1 := hmode.trans (mul_le_mul_right (add_le_add hV (ENNReal.ofReal_le_ofReal hG)) _)
  have hL : ‖k‖ₑ ^ (2 * (s / (2 + s))) * ‖h₀‖ₑ ^ 2 =
      ENNReal.ofReal (‖k‖ ^ (2 * (s / (2 + s))) * ‖h₀‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by positivity), ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hR : (9216 : ℝ≥0∞) * (ENNReal.ofReal V + ENNReal.ofReal G) =
      ENNReal.ofReal (9216 * (V + G)) := by
    rw [← ENNReal.ofReal_add hV0 (hG0.trans hG), ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [hL, hR] at h1
  have hVG : 0 ≤ 9216 * (V + G) := by have := hG0.trans hG; positivity
  exact (ENNReal.ofReal_le_ofReal_iff hVG).1 h1

/-- The arithmetic of the high-mode bound. -/
private theorem high_mode_arith {F Y T Tχ Kr Fχ Ft M κ c₀ B W ρ δ X Rk : ℝ} (hκ : 0 ≤ κ)
    (hW : 0 ≤ W) (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hB : 0 ≤ B)
    (hXd : X = 4 * 9216 * ((max M 0 * (2 + κ) + κ) / c₀ + B * (2 + κ)) / δ + 1) (hRk : X ≤ Rk)
    (hρW : 2 * (ρ * (W * (2 + κ))) ≤ δ / 2) (hT : T ^ 2 ≤ (1 + κ) * (F ^ 2 + Y ^ 2))
    (htail : Ft ^ 2 ≤ ρ * (W * (T ^ 2 + F ^ 2))) (hTχ : Tχ ^ 2 ≤ M * (T ^ 2 + F ^ 2))
    (hKr : Kr ≤ κ * F ^ 2)
    (hmode : Rk * Fχ ^ 2 ≤ 9216 * ((Tχ ^ 2 + Kr) / c₀ + B * (F ^ 2 + T ^ 2 + Y ^ 2)))
    (hsplit : F ≤ Fχ + Ft) (hF : 0 ≤ F) :
    F ^ 2 ≤ δ * (F ^ 2 + Y ^ 2) := by
  have h10 : F ^ 2 ≤ 2 * Fχ ^ 2 + 2 * Ft ^ 2 :=
    (pow_le_pow_left₀ hF hsplit 2).trans (by nlinarith [sq_nonneg (Fχ - Ft)])
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = F ^ 2 + Y ^ 2 := ⟨_, rfl⟩
  rw [← hQd] at hT ⊢
  have hQ : 0 ≤ Q := by rw [hQd]; positivity
  obtain ⟨M', hM'd⟩ : ∃ M', M' = max M 0 := ⟨_, rfl⟩
  have hM' : 0 ≤ M' := hM'd ▸ le_max_right _ _
  obtain ⟨Kχ, hKχd⟩ : ∃ Kχ, Kχ = (M' * (2 + κ) + κ) / c₀ + B * (2 + κ) := ⟨_, rfl⟩
  have hKχ : 0 ≤ Kχ := by rw [hKχd]; positivity
  rw [← hM'd, ← hKχd] at hXd
  have hTF : T ^ 2 + F ^ 2 ≤ (2 + κ) * Q := by rw [hQd] at hT ⊢; nlinarith [sq_nonneg Y]
  -- the tail
  have h1 : 2 * Ft ^ 2 ≤ δ / 2 * Q := by
    have h2 : Ft ^ 2 ≤ ρ * (W * ((2 + κ) * Q)) :=
      htail.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTF hW) hρ)
    calc 2 * Ft ^ 2 ≤ 2 * (ρ * (W * ((2 + κ) * Q))) := by linarith
      _ = 2 * (ρ * (W * (2 + κ))) * Q := by ring
      _ ≤ δ / 2 * Q := mul_le_mul_of_nonneg_right hρW hQ
  -- the cut-off part
  have hV : (Tχ ^ 2 + Kr) / c₀ + B * (F ^ 2 + T ^ 2 + Y ^ 2) ≤ Kχ * Q := by
    have h3 : Tχ ^ 2 ≤ M' * ((2 + κ) * Q) :=
      hTχ.trans ((mul_le_mul_of_nonneg_right (hM'd ▸ le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hTF hM'))
    have hFQ : F ^ 2 ≤ Q := by rw [hQd]; nlinarith [sq_nonneg Y]
    have h4 : Kr ≤ κ * Q := hKr.trans (mul_le_mul_of_nonneg_left hFQ hκ)
    have h5 : (Tχ ^ 2 + Kr) / c₀ ≤ (M' * (2 + κ) + κ) * Q / c₀ :=
      div_le_div_of_nonneg_right (by linarith [mul_comm M' ((2 + κ) * Q)]) hc₀.le
    have h6 : B * (F ^ 2 + T ^ 2 + Y ^ 2) ≤ B * (2 + κ) * Q := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB
      rw [hQd] at hTF ⊢; nlinarith [sq_nonneg Y]
    calc _ ≤ (M' * (2 + κ) + κ) * Q / c₀ + B * (2 + κ) * Q := add_le_add h5 h6
      _ = Kχ * Q := by rw [hKχd]; ring
  have hX : 0 < X := by rw [hXd]; positivity
  have hXK : 2 * (9216 * Kχ) ≤ δ / 2 * X := by
    rw [hXd]
    have : δ / 2 * (4 * 9216 * Kχ / δ) = 2 * (9216 * Kχ) := by field_simp; ring
    rw [mul_add, this, mul_one]
    linarith
  have h7 : X * Fχ ^ 2 ≤ 9216 * (Kχ * Q) :=
    (mul_le_mul_of_nonneg_right hRk (sq_nonneg _)).trans (hmode.trans
      (mul_le_mul_of_nonneg_left hV (by norm_num)))
  have h8 : 2 * Fχ ^ 2 ≤ δ / 2 * Q := by
    have h9 : X * (2 * Fχ ^ 2) ≤ X * (δ / 2 * Q) := by
      have := mul_le_mul_of_nonneg_right hXK hQ
      calc X * (2 * Fχ ^ 2) = 2 * (X * Fχ ^ 2) := by ring
        _ ≤ 2 * (9216 * (Kχ * Q)) := by linarith
        _ = 2 * (9216 * Kχ) * Q := by ring
        _ ≤ δ / 2 * X * Q := this
        _ = X * (δ / 2 * Q) := by ring
    exact le_of_mul_le_mul_left h9 hX
  linarith

/-- **The high Fourier modes of `L(µ)_D` are uniformly small** (the repair of AMSY Lemma 4.1:
Bouchut's Theorem 1.3 after a velocity cutoff, and the weighted spectral gap for the tails).
Under `HΛ` and the kernel hypotheses with `γ + 2s > 0`, for every `δ > 0` there is `N` such
that on every mode `n` with `|n| ≥ N` and every `f ∈ D(Lₙ - K)`,
`‖f‖² ≤ δ (‖f‖² + ‖(Lₙ - K) f‖²)`. -/
theorem exists_norm_sq_le_of_le_norm_waveVector (h : NonCutoff.HasAngularTailBound K s C)
    (hs : 0 < s) (hs' : s < 1) (hγ0 : 0 < γ + 2 * s) (ha : 0 < a) (haπ : a ≤ Real.pi)
    (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hΛ : DissipativeEstimate K χ ε s c₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ n : Fin 3 → ℤ, N ≤ ‖waveVector n‖ →
      ∀ f : (dissipativeModeOperator K χ ε n).domain, ‖(f : GaussianVelocitySpace 3)‖ ^ 2 ≤
        δ * (‖(f : GaussianVelocitySpace 3)‖ ^ 2 + ‖dissipativeModeOperator K χ ε n f‖ ^ 2) := by
  obtain ⟨CW, hCW, hW⟩ := exists_lintegral_bracket_rpow_le hs hs' hγ0.le ha haπ hc hk hlow
  obtain ⟨M, hM⟩ := exists_cutoffL2_mem_domain h hs hs' hγ0.le ha haπ hc hk hlow
  set Kb := gaussianBoundedPart K χ ε
  set κ := ‖Kb‖
  set W := CW.toReal
  have hκ : 0 ≤ κ := norm_nonneg _
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  -- the velocity cutoff
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 2 * ((((R : ℝ) + 1) ^ (γ + 2 * s))⁻¹ * (W * (2 + κ))) ≤ δ / 2 := by
    have h1 : Tendsto (fun R : ℕ => ((R : ℝ) + 1) ^ (γ + 2 * s)) atTop atTop :=
      (tendsto_rpow_atTop hγ0).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 := ((tendsto_inv_atTop_zero.comp h1).mul_const (W * (2 + κ))).const_mul 2
    rw [zero_mul, mul_zero] at h2
    exact ((tendsto_order.1 h2).2 _ (half_pos hδ)).exists.imp fun R hR => hR.le
  obtain ⟨B, hB0, hsrc⟩ := exists_isStationaryDivSourceTransportMode_cutoffL2 (χ := χ) (ε := ε) h
    hs.le hs' hγ0.le hk R
  refine ⟨max 1 ((4 * 9216 * ((max M 0 * (2 + κ) + κ) / c₀ + B * (2 + κ)) / δ + 1) ^
    (1 / (2 * (s / (2 + s))))), fun n hn f => ?_⟩
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = 4 * 9216 * ((max M 0 * (2 + κ) + κ) / c₀ + B * (2 + κ)) / δ + 1 :=
    ⟨_, rfl⟩
  rw [← hXd] at hn
  have hX : 0 < X := by rw [hXd]; positivity
  have hs'0 : 0 < 2 * (s / (2 + s)) := by positivity
  have hk1 : 1 ≤ ‖waveVector n‖ := (le_max_left _ _).trans hn
  have hkX : X ≤ ‖waveVector n‖ ^ (2 * (s / (2 + s))) := by
    have h1 : X ^ (1 / (2 * (s / (2 + s)))) ≤ ‖waveVector n‖ := (le_max_right _ _).trans hn
    calc X = (X ^ (1 / (2 * (s / (2 + s))))) ^ (2 * (s / (2 + s))) := by
          rw [← Real.rpow_mul hX.le, one_div, inv_mul_cancel₀ hs'0.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 hs'0.le
  -- (A) the form is bounded by the graph norm
  have hT := sq_le_of_re_inner_eq (re_inner_dissipativeModeOperator_self (χ := χ) (ε := ε) h hs
    hs' hγ0.le ha haπ hc hk hlow n f)
  -- (B) the velocity tail
  have htail := norm_sub_cutoffL2_sq_le hCW hW hγ0.le R (modeOperatorFormElem (K := K) (n := n) f)
  -- (C) Bouchut's Theorem 1.3 for the cut-off mode
  obtain ⟨hmem, hTχ⟩ := hM R (modeOperatorFormElem (K := K) (n := n) f)
  obtain ⟨g₀, gs, heq, hgb⟩ := hsrc n f
  have hcoer := formCoercive_of_dissipative (χ := χ) (ε := ε) h hs hs' hγ0.le hk hc₀ hΛ
    ⟨_, hmem⟩
  have hmode := mode_estimate_real heq hs.le hk1
    (div_nonneg ((mul_nonneg hc₀.le (sq_nonneg _)).trans hcoer.1) hc₀.le) hcoer.2 hgb
  have hKr := re_inner_apply_self_le Kb (norm_cutoffL2_apply_le R (f : GaussianVelocitySpace 3))
  have hsplit : ‖(f : GaussianVelocitySpace 3)‖ ≤ ‖cutoffL2 R (f : GaussianVelocitySpace 3)‖ +
      ‖(f : GaussianVelocitySpace 3) - cutoffL2 R (f : GaussianVelocitySpace 3)‖ := by
    have h1 := norm_add_le (cutoffL2 R (f : GaussianVelocitySpace 3))
      ((f : GaussianVelocitySpace 3) - cutoffL2 R (f : GaussianVelocitySpace 3))
    rwa [add_sub_cancel] at h1
  exact high_mode_arith hκ hW0 (inv_nonneg.2 (by positivity)) hδ hc₀ hB0 hXd hkX hR hT htail
    hTχ hKr hmode hsplit (norm_nonneg _)

end HighModes

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.WeightedDissipation.WeakFormBridge
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.Dissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedDissipation.TailWeighted
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.CutoffIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.Dissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.GrazingDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-!
# AMSY Theorem 4.3: the choice of `ν`, `ε₀` and `δ`

AMSY Theorem 4.3 combines Propositions 4.6 and 4.7: the tail coefficient
`‖(1 - cos^{2k-3-γ}(θ/2) - 2(1 + ν) sin^{k-(3+γ)/2}(θ/2)) b₁‖` is bounded below uniformly in
small `ε` (by the lower bound on `b` near grazing), the grazing error of Proposition 4.6 tends
to `0` with `ε`, so `ε₀` is chosen first and `δ` afterwards.

This file proves the lower bound (`exists_tailCoefficient_ge`) and the combination
(`exists_weighted_dissipation_of_grazing`), with Proposition 4.6 entering through its
conclusion (the grazing pairing is small for small `ε`).

## Repairs (recorded in the design note)

* The positivity of the tail coefficient needs `ν` small (the paper allows any `ν ≤ 1`); `ν`
  is chosen here.
* Theorem 4.3 assumes `k > 9/2 + γ/2 + 2s` but uses Proposition 4.7, which assumes
  `k > 4 + (3+γ)/2`; both are assumed.
-/

open MeasureTheory Set PDEResLib Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-! ### The lower bound of the tail coefficient -/

/-- `∫_{-1}^{1} A(t) dt = ∫_0^π sin θ A(cos θ) dθ` (through the sphere). -/
theorem lintegral_Ioo_eq_angularMass {A : ℝ → ℝ} (hA : Measurable A) :
    ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (A t) = angularMass A := by
  obtain ⟨e, he⟩ := exists_norm_eq V (by norm_num : 0 ≤ (1 : ℝ))
  have h1 := lintegral_toSphere_comp_inner_eq_lintegral_Ioo (E := V) (by simp [Vel]) he
    hA.ennreal_ofReal
  have h2 := lintegral_sphere_eq_angularMass hA he
  change ∫⁻ σ : sphere (0 : V) 1, ENNReal.ofReal (A ⟪e, (σ : V)⟫)
    ∂(volume : Measure V).toSphere = _ at h2
  rw [h1, show (3 : ℕ) - 1 = 2 from rfl, UnitSphereArea.unitSphereArea_two] at h2
  exact (ENNReal.mul_right_inj (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).1 h2

/-- **`∫ b₁ sin²(θ/2) ≥ L₀ > 0`** uniformly in `ε ≤ a/2`, from the lower bound near grazing. -/
theorem exists_lintegral_angularTruncation_sinHalf_sq_ge {K : CollisionKernel 3} {s a c : ℝ}
    (hs : 0 < s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (hb : Measurable K.ang) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ ε : ℝ, 0 < ε → 2 * ε ≤ a →
      ENNReal.ofReal L₀ ≤ ∫⁻ t in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((K.angularTruncation ε).ang t * sinHalf t ^ 2) := by
  have hsa : 0 < Real.sin (a / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  refine ⟨c * a ^ (-1 - 2 * s) * Real.sin (a / 4) ^ 2 * (a / 2), by positivity,
    fun ε hε h2ε => ?_⟩
  have hsh : Measurable sinHalf := by unfold sinHalf; fun_prop
  rw [lintegral_Ioo_eq_angularMass (A := fun t => (K.angularTruncation ε).ang t * sinHalf t ^ 2)
    ((K.measurable_angularTruncation_ang hb ε).mul (hsh.pow_const 2))]
  unfold angularMass
  have hsub : Ioo (a / 2) a ⊆ Ioo 0 Real.pi := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  calc ENNReal.ofReal (c * a ^ (-1 - 2 * s) * Real.sin (a / 4) ^ 2 * (a / 2))
      = ∫⁻ θ in Ioo (a / 2) a, ENNReal.ofReal (c * a ^ (-1 - 2 * s) * Real.sin (a / 4) ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ∫⁻ θ in Ioo (a / 2) a, ENNReal.ofReal (Real.sin θ) *
          ENNReal.ofReal ((K.angularTruncation ε).ang (Real.cos θ) *
            sinHalf (Real.cos θ) ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
        have hθπ := hsub hθ
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθπ.1.le hθπ.2.le
        rw [← ENNReal.ofReal_mul hsin]
        refine ENNReal.ofReal_le_ofReal ?_
        have htr : (K.angularTruncation ε).ang (Real.cos θ) = K.ang (Real.cos θ) := by
          simp only [CollisionKernel.angularTruncation, Boltzmann.angularTruncation,
            Real.arccos_cos hθπ.1.le hθπ.2.le, if_pos (show ε < θ by linarith [hθ.1])]
        have hshθ : sinHalf (Real.cos θ) = Real.sin (θ / 2) := by
          have hmem : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
          rw [← sin_arccos_div_two hmem, Real.arccos_cos hθπ.1.le hθπ.2.le]
        rw [htr, hshθ]
        have h1 : c * a ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ) :=
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hθπ.1 hθ.2.le
            (by linarith)) hc.le).trans (hlow θ ⟨hθπ.1, hθ.2.le⟩)
        have h2 : Real.sin (a / 4) ≤ Real.sin (θ / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [hθ.2]) (by linarith [hθ.1])
        have h3 : Real.sin (a / 4) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
          pow_le_pow_left₀ hsa.le h2 2
        have h4 : 0 < c * a ^ (-1 - 2 * s) := mul_pos hc (Real.rpow_pos_of_pos ha _)
        calc c * a ^ (-1 - 2 * s) * Real.sin (a / 4) ^ 2
            ≤ Real.sin θ * K.ang (Real.cos θ) * Real.sin (θ / 2) ^ 2 :=
              mul_le_mul h1 h3 (by positivity) (by linarith)
          _ = _ := by ring
    _ ≤ _ := lintegral_mono_set hsub

/-- **The tail coefficient is bounded below** for small `ν` and `ε`: if `k > 4 + (3+γ)/2`, there
are `ν ∈ (0, 1]` and `T₀ > 0` with `tailCoefficient K ε k γ ν ≥ T₀` for `0 < ε ≤ a/2`
(AMSY, remark before the proof of Proposition 4.7, and the proof of Theorem 4.3). -/
theorem exists_tailCoefficient_ge {K : CollisionKernel 3} {s γ a c : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hs : 0 < s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {k : ℝ} (hk : (11 + γ) / 2 < k) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 ∧ ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ ε : ℝ, 0 < ε → 2 * ε ≤ a →
      T₀ ≤ tailCoefficient K ε k γ ν := by
  have hb := h.measurable_ang
  obtain ⟨L₀, hL₀, hL⟩ := exists_lintegral_angularTruncation_sinHalf_sq_ge hs ha haπ hc hlow hb
  set e := (k - (3 + γ) / 2) / 2 - 1
  have he : 1 < e := by simp only [e]; linarith
  set r := 2 * (1 / 2 : ℝ) ^ e
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    have : (1 / 2 : ℝ) ^ e < (1 / 2) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) he
    simp only [r]; rw [Real.rpow_one] at this; linarith
  set ν := min 1 ((r⁻¹ - 1) / 2)
  have hν0 : 0 < ν := lt_min one_pos (by
    have : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
    linarith)
  have hνr : (1 + ν) * r ≤ (1 + r) / 2 := by
    have h1 : ν ≤ (r⁻¹ - 1) / 2 := min_le_right _ _
    have h2 : ((r⁻¹ - 1) / 2) * r = (1 - r) / 2 := by field_simp
    nlinarith
  set κ := (1 - r) / 2
  have hκ : 0 < κ := by simp only [κ]; linarith
  refine ⟨ν, hν0, min_le_left _ _, Real.pi * κ * L₀, by positivity, fun ε hε h2ε => ?_⟩
  have hε' : ε ∈ Ioc 0 Real.pi := ⟨hε, by linarith⟩
  have hbi := integrableOn_angularTruncation_ang h hε'
  have hsh : Measurable sinHalf := by unfold sinHalf; fun_prop
  have hb₁ := K.measurable_angularTruncation_ang hb ε
  -- the pointwise bound `bracket ≥ κ sin²(θ/2)`
  have hpt : ∀ t ∈ Ioo (-1 : ℝ) 1, κ * ((K.angularTruncation ε).ang t * sinHalf t ^ 2) ≤
      (K.angularTruncation ε).ang t *
        (1 - commutatorCosine (2 * k - 3 - γ) t - 2 * (1 + ν) * sinHalf t ^ (k - (3 + γ) / 2)) := by
    intro t ht
    have hb0 := (K.angularTruncation ε).ang_nonneg t
    by_cases hz : (K.angularTruncation ε).ang t = 0
    · rw [hz]; simp
    have ht0 : 0 ≤ t := by
      by_contra hn
      exact hz (angularTruncation_ang_eq_zero_of_neg hfwd ε ⟨ht.1.le, lt_of_not_ge hn⟩)
    have hmem : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    set x := Real.sqrt ((1 + t) / 2)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hx1 : x ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht.2])
    have hx2 : x ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by linarith)
    have hsh2 : sinHalf t ^ 2 = (1 - t) / 2 := Real.sq_sqrt (by linarith [ht.2])
    have hcc : commutatorCosine (2 * k - 3 - γ) t ≤ x ^ 2 := by
      change Real.cos (Real.arccos t / 2) ^ (2 * k - 3 - γ) ≤ _
      rw [cos_arccos_div_two hmem, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 (by norm_num) (by push_cast; linarith)
    have hsh0 := sinHalf_nonneg t
    have hshle : sinHalf t ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt (by linarith)
    have hpow : sinHalf t ^ (k - (3 + γ) / 2) ≤ (1 / 2) ^ e * sinHalf t ^ 2 := by
      have hsplit : sinHalf t ^ (k - (3 + γ) / 2) =
          sinHalf t ^ (k - (3 + γ) / 2 - 2) * sinHalf t ^ 2 := by
        rcases eq_or_lt_of_le hsh0 with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
        · rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc sinHalf t ^ (k - (3 + γ) / 2 - 2) ≤ Real.sqrt (1 / 2) ^ (k - (3 + γ) / 2 - 2) :=
            Real.rpow_le_rpow hsh0 hshle (by linarith)
        _ = (1 / 2) ^ e := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; simp only [e]; ring
    have hkey : κ * sinHalf t ^ 2 ≤ 1 - commutatorCosine (2 * k - 3 - γ) t -
        2 * (1 + ν) * sinHalf t ^ (k - (3 + γ) / 2) := by
      have h1 : 2 * (1 + ν) * sinHalf t ^ (k - (3 + γ) / 2) ≤ (1 + ν) * r * sinHalf t ^ 2 := by
        have := mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ 2 * (1 + ν))
        simp only [r]; nlinarith
      have h2 : (1 + ν) * r * sinHalf t ^ 2 ≤ (1 + r) / 2 * sinHalf t ^ 2 :=
        mul_le_mul_of_nonneg_right hνr (sq_nonneg _)
      have h3 : 1 - commutatorCosine (2 * k - 3 - γ) t ≥ sinHalf t ^ 2 := by
        rw [hsh2]; linarith
      simp only [κ]; nlinarith
    calc κ * ((K.angularTruncation ε).ang t * sinHalf t ^ 2)
        = (K.angularTruncation ε).ang t * (κ * sinHalf t ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hkey hb0
  -- integrate
  have hbound (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : |1 - commutatorCosine (2 * k - 3 - γ) t -
      2 * (1 + ν) * sinHalf t ^ (k - (3 + γ) / 2)| ≤ 6 := by
    have h1 := abs_commutatorCosine_le_one (by linarith : 0 ≤ 2 * k - 3 - γ) t
    have h2 : sinHalf t ^ (k - (3 + γ) / 2) ≤ 1 :=
      Real.rpow_le_one (sinHalf_nonneg t) (sinHalf_le_one ht.1.le) (by linarith)
    have h3 : 0 ≤ sinHalf t ^ (k - (3 + γ) / 2) := Real.rpow_nonneg (sinHalf_nonneg t) _
    have hν1 : ν ≤ 1 := min_le_left _ _
    rw [abs_le]; constructor <;> nlinarith [abs_le.1 h1]
  have hI : IntegrableOn (fun t => (K.angularTruncation ε).ang t *
      (1 - commutatorCosine (2 * k - 3 - γ) t - 2 * (1 + ν) * sinHalf t ^ (k - (3 + γ) / 2)))
      (Ioo (-1 : ℝ) 1) := by
    refine Integrable.mono' (hbi.const_mul 6) ((hb₁.mul ((measurable_const.sub
      (measurable_commutatorCosine _)).sub (measurable_const.mul (hsh.pow_const _)))
      ).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, Real.norm_of_nonneg ((K.angularTruncation ε).ang_nonneg t), mul_comm 6]
    exact mul_le_mul_of_nonneg_left (hbound t ht) ((K.angularTruncation ε).ang_nonneg t)
  have hJ : IntegrableOn (fun t => (K.angularTruncation ε).ang t * sinHalf t ^ 2)
      (Ioo (-1 : ℝ) 1) := by
    refine Integrable.mono' hbi ((hb₁.mul (hsh.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h0 := (K.angularTruncation ε).ang_nonneg t
    have hs1 : sinHalf t ^ 2 ≤ 1 := by
      have := sinHalf_le_one ht.1.le; have := sinHalf_nonneg t; nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
    exact mul_le_of_le_one_right h0 hs1
  have hJL : L₀ ≤ ∫ t in Ioo (-1 : ℝ) 1, (K.angularTruncation ε).ang t * sinHalf t ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t =>
      mul_nonneg ((K.angularTruncation ε).ang_nonneg t) (sq_nonneg _))
      hJ.aestronglyMeasurable]
    have hfin : ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((K.angularTruncation ε).ang t *
        sinHalf t ^ 2) ≠ ⊤ := by
      refine (lt_of_le_of_lt (lintegral_mono fun t => ?_) hJ.hasFiniteIntegral).ne
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 (hL ε hε h2ε)
  have hmono := setIntegral_mono_on (hJ.const_mul κ) hI measurableSet_Ioo hpt
  rw [integral_const_mul] at hmono
  unfold tailCoefficient
  have hπ := Real.pi_pos
  calc Real.pi * κ * L₀ ≤ Real.pi * (κ * ∫ t in Ioo (-1 : ℝ) 1,
      (K.angularTruncation ε).ang t * sinHalf t ^ 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hJL hκ.le) hπ.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono hπ.le

/-- `windowCutoff δ = 1` on `[δ, δ⁻¹]`. -/
theorem windowCutoff_eq_one {δ r : ℝ} (h1 : δ ≤ r) (h2 : r ≤ δ⁻¹) : windowCutoff δ r = 1 := by
  rw [windowCutoff_apply, Set.indicator_of_mem (show r ∈ Icc δ δ⁻¹ from ⟨h1, h2⟩)]; rfl

/-- **AMSY Theorem 4.3** (Schwartz form), given the conclusion of Proposition 4.6 (`hgraz`:
the grazing pairing is `≤ η ‖⟨v⟩^{k+γ/2} h‖²` once `ε` is small). There are `ε₀, δ, c₀ > 0` with

  `⟨-B_{δ,ε₀} h, h ⟨v⟩^{2k}⟩ = tailPairing + grazingPairing ≤ -c₀ ‖⟨v⟩^{k+γ/2} h‖²`

for every real Schwartz `h`, with `χ = windowCutoff δ`. -/
theorem exists_weighted_dissipation_of_grazing {K : CollisionKernel 3} {s γ a c : ℝ}
    {C : ℝ≥0} (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hkm : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs : 0 < s) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    {k : ℝ} (hk : (11 + γ) / 2 < k)
    (hgraz : ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ f : 𝓢(V, ℝ), grazingPairing K ε k f ≤ η * ∫ v, bracket v ^ (2 * k + γ) * f v ^ 2) :
    ∃ ε δ c₀ : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < c₀ ∧ ∀ f : 𝓢(V, ℝ),
      tailPairing K (windowCutoff δ) ε k f + grazingPairing K ε k f ≤
        -c₀ * ∫ v, bracket v ^ (2 * k + γ) * f v ^ 2 := by
  obtain ⟨c₁, hc₁, h47⟩ := exists_tailPairing_le h hfwd hkm hkin hγ hγ₁
  obtain ⟨ν, hν, hν₁, T₀, hT₀, hT⟩ :=
    exists_tailCoefficient_ge h hfwd hs ha haπ hc hlow hk
  obtain ⟨ε₀, hε₀, hg⟩ := hgraz (c₁ * T₀ / 4) (by positivity)
  set ε := min (a / 2) ε₀
  have hε : 0 < ε := lt_min (by linarith) hε₀
  have h2ε : 2 * ε ≤ a := by have := min_le_left (a / 2) ε₀; linarith
  have hεπ : ε ∈ Ioc 0 Real.pi := ⟨hε, by linarith⟩
  have hTε := hT ε hε h2ε
  obtain ⟨δ₀, hδ₀, hδ⟩ := h47 (k := k) (ν := ν) (ε := ε) (by linarith) hν hν₁ hεπ (by linarith)
  refine ⟨ε, δ₀, c₁ * T₀ / 4, hε, hδ₀, by positivity, fun f => ?_⟩
  have h1 := hδ δ₀ hδ₀ le_rfl (windowCutoff δ₀) (fun r h1 h2 => windowCutoff_eq_one h1 h2) f
  have h2 := hg ε hε (min_le_right _ _) f
  have hY : 0 ≤ ∫ v, bracket v ^ (2 * k + γ) * f v ^ 2 :=
    integral_nonneg fun v => mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _)
  have h3 : -(c₁ / 2 * tailCoefficient K ε k γ ν) * ∫ v, bracket v ^ (2 * k + γ) * f v ^ 2 ≤
      -(c₁ / 2 * T₀) * ∫ v, bracket v ^ (2 * k + γ) * f v ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hY
  nlinarith

end KineticTheory.Boltzmann.AMSY

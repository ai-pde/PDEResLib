import PDEResLib.KineticTheory.AveragingLemma.FrequencyMode
import PDEResLib.KineticTheory.AveragingLemma.TimeFrequency
import PDEResLib.KineticTheory.AveragingLemma.TransportMode

/-!
# Kinetic transport with a velocity-divergence source at a single mode

Bouchut's Theorem 1.3 (J. Math. Pures Appl. 81 (2002)) with `p = 2`, `r = 0` and `m = 1`, at
one Fourier mode. At time frequency `τ` and spatial frequency `k` the equation is
`2πi (τ + ⟪v, k⟫) f = g₀ + ∑ⱼ ∂_{vⱼ} gⱼ` in tempered distributions in `v`, with
`f, g₀, gⱼ ∈ L²_v`. The source is not in `L²_v`.

After a Fourier transform in velocity the equation says that `𝓕f` has a weak derivative along `k`
whose size at `η` is `|𝓕g₀(η)| + 2π |η| |𝓕g(η)|`. The frequency-shift argument of
Proposition 1.1 only uses this derivative on the segments from the low-frequency ball `|η| < R`,
which stay in `|η| < 3R`; there the growing factor is at most `3R`. With the scale
`R = b |k| ^ (1 / (2 + s))` this gives a spatial gain of order `s / (2 + s)`.

## Main results

* `hasWeakLineDeriv_of_lineDerivOp_eq_add_sum`: a distributional derivative equal to an `L²`
  function plus temperate multiples of `L²` functions is a weak derivative.
* `IsWeakDivSourceTransportMode`: the weak mode equation with source `g₀ + div_v g`.
* `IsWeakDivSourceTransportMode.hasWeakLineDeriv_fourier`: its velocity Fourier transform.
* `spatialFrequencyEnergy_le_velocityFrequencyEnergy_add_localDeriv`: the scaled estimate for a
  weak derivative bounded by `P₀ + |η|² P₁`.
* `IsWeakDivSourceTransportMode.spatialFrequencyEnergy_le`: the mode estimate.
-/

open MeasureTheory PDEResLib FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace LineDeriv ContDiff

noncomputable section

namespace KineticTheory.AveragingLemma

/-! ### Weak derivatives that are not square integrable -/

section WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.HasTemperateGrowth]
  [IsLocallyFiniteMeasure μ]

/-- If the distributional derivative of `f ∈ L²` along `v` is `g₀ + ∑ᵢ cᵢ gᵢ` with
`g₀, gᵢ ∈ L²` and temperate-growth multipliers `cᵢ`, then the locally integrable function
`g₀ + ∑ᵢ cᵢ gᵢ` is a weak derivative of `f` along `v`. -/
theorem hasWeakLineDeriv_of_lineDerivOp_eq_add_sum {ι : Type*} [Fintype ι]
    {f g₀ : Lp ℂ 2 μ} {g : ι → Lp ℂ 2 μ} {c : ι → E → ℂ} (hc : ∀ i, (c i).HasTemperateGrowth)
    {v : E}
    (h : ∂_{v} (f : 𝓢'(E, ℂ)) = (g₀ : 𝓢'(E, ℂ)) + ∑ i, smulLeftCLM ℂ (c i) (g i : 𝓢'(E, ℂ))) :
    HasWeakLineDeriv μ ⊤ f v (fun x => g₀ x + ∑ i, c i x * g i x) := by
  have hloc (u : Lp ℂ 2 μ) : LocallyIntegrable u μ :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  have hlocc (i : ι) : LocallyIntegrable (fun x => c i x * g i x) μ := by
    rw [← locallyIntegrableOn_univ] at *
    exact ((hloc (g i)).locallyIntegrableOn _).continuousOn_mul
      (hc i).1.continuous.continuousOn isClosed_univ.isLocallyClosed
  have hsum : LocallyIntegrable (fun x => g₀ x + ∑ i, c i x * g i x) μ :=
    (hloc g₀).add (by simpa only [Finset.sum_fn] using
      locallyIntegrable_finsetSum' Finset.univ fun i _ => hlocc i)
  refine hasWeakLineDeriv_iff.2 ⟨(hloc f).locallyIntegrableOn _, hsum.locallyIntegrableOn _,
    fun φ hφ hφc _ => ?_⟩
  let ψ : 𝓢(E, ℂ) :=
    (hφc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  have hψ (x : E) : ψ x = (φ x : ℂ) := rfl
  have hdψ (x : E) : (∂_{v} ψ) x = (fderiv ℝ φ x v : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x
      (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] ℂ => L v) h
  have hint (χ : 𝓢(E, ℂ)) (u : Lp ℂ 2 μ) : Integrable (fun x => χ x * u x) μ :=
    (χ.memLp 2 μ).integrable_mul (Lp.memLp u)
  have h1 := congrArg (fun T : 𝓢'(E, ℂ) => T ψ) h
  simp only [lineDerivOp_apply_apply, add_apply, map_neg,
    Lp.toTemperedDistribution_apply, FunLike.coe_sum, Finset.sum_apply,
    smulLeftCLM_apply_apply, SchwartzMap.smulLeftCLM_apply_apply (hc _), smul_eq_mul,
    hdψ, hψ] at h1
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, Complex.real_smul]
  have hi₀ : Integrable (fun x => (φ x : ℂ) * g₀ x) μ := by
    simpa only [hψ] using hint ψ g₀
  have hi (i : ι) : Integrable (fun x => (φ x : ℂ) * (c i x * g i x)) μ := by
    simpa only [SchwartzMap.smulLeftCLM_apply_apply (hc i), smul_eq_mul, hψ, mul_assoc,
      mul_left_comm (φ _ : ℂ)] using hint (SchwartzMap.smulLeftCLM ℂ (c i) ψ) (g i)
  have hsplit : ∫ x, (φ x : ℂ) * (g₀ x + ∑ i, c i x * g i x) ∂μ =
      ∫ x, (φ x : ℂ) * g₀ x ∂μ + ∑ i, ∫ x, c i x * (φ x : ℂ) * g i x ∂μ := by
    simp only [mul_add, Finset.mul_sum]
    rw [integral_add hi₀ (integrable_finsetSum _ fun i _ => hi i),
      integral_finsetSum _ fun i _ => hi i]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall
      fun x => by ring)
  rw [hsplit, ← h1, neg_neg]

end WeakDeriv

variable {d : ℕ}

/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (Vel d))`. -/
local notation "L²ᵥ" => Lp ℂ 2 (volume : Measure (Vel d))

/-! ### The mode equation and its velocity Fourier transform -/

/-- The weak transport equation at time frequency `τ` and spatial frequency `k` with source
`g₀ + ∑ⱼ ∂_{vⱼ} gⱼ`: `g₀ + ∑ⱼ ∂_{vⱼ} gⱼ = 2πi (τ + ⟪v, k⟫) f` in `𝓢'(ℝᵈ_v)`. This is the
`r = 0`, `m = 1` source of Bouchut's Theorem 1.3 at one Fourier mode, with the Fourier kernel
`exp(-2πi⟪x,k⟫)`. -/
def IsWeakDivSourceTransportMode (τ : ℝ) (k : Vel d) (f g₀ : L²ᵥ) (g : Fin d → L²ᵥ) : Prop :=
  Lp.toTemperedDistribution g₀ +
      ∑ j, ∂_{EuclideanSpace.basisFun (Fin d) ℝ j} (Lp.toTemperedDistribution (g j)) =
    (2 * (Real.pi : ℂ) * τ * Complex.I) • Lp.toTemperedDistribution f +
    (2 * (Real.pi : ℂ) * Complex.I) •
      smulLeftCLM ℂ (fun v : Vel d => (⟪v, k⟫ : ℂ)) (Lp.toTemperedDistribution f)

/-- The stationary case of `IsWeakDivSourceTransportMode`. -/
abbrev IsStationaryDivSourceTransportMode (k : Vel d) (f g₀ : L²ᵥ) (g : Fin d → L²ᵥ) : Prop :=
  IsWeakDivSourceTransportMode 0 k f g₀ g

/-- An `L²` source is the case `g = 0` of a divergence source. -/
theorem IsWeakTransportMode.isWeakDivSourceTransportMode {τ : ℝ} {k : Vel d} {f g₀ : L²ᵥ}
    (h : IsWeakTransportMode τ k f g₀) : IsWeakDivSourceTransportMode τ k f g₀ 0 := by
  have h0 : Lp.toTemperedDistribution (0 : L²ᵥ) = 0 :=
    map_zero (Lp.toTemperedDistributionCLM ℂ volume 2)
  simp only [IsWeakDivSourceTransportMode, Pi.zero_apply, h0, LineDeriv.lineDerivOp_zero,
    Finset.sum_const_zero, add_zero]
  exact h

/-- The velocity Fourier transform of the mode equation: `𝓕f` has the weak derivative
`2πiτ 𝓕f - (𝓕g₀ + ∑ⱼ 2πi ηⱼ 𝓕gⱼ)` along `k`, which need not be square integrable. -/
theorem IsWeakDivSourceTransportMode.hasWeakLineDeriv_fourier {τ : ℝ} {k : Vel d}
    {f g₀ : L²ᵥ} {g : Fin d → L²ᵥ} (h : IsWeakDivSourceTransportMode τ k f g₀ g) :
    HasWeakLineDeriv volume ⊤ (𝓕 f : L²ᵥ) k
      (fun η => ((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I * (𝓕 f : L²ᵥ) η -
        ((𝓕 g₀ : L²ᵥ) η +
          ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (η j : ℂ) * (𝓕 (g j) : L²ᵥ) η)) := by
  let c : ℂ := ((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I
  let e : Fin d → Vel d := EuclideanSpace.basisFun (Fin d) ℝ
  let ι : Fin d → Vel d → ℂ := fun j η => (⟪η, e j⟫ : ℂ)
  let sym : Fin d → Vel d → ℂ := fun j => (-(2 * (Real.pi : ℂ) * Complex.I)) • ι j
  have hι (j : Fin d) : (ι j).HasTemperateGrowth := by
    have : ι j = fun η : Vel d => ((innerSL ℝ (e j) η : ℝ) : ℂ) := by
      ext η
      simp only [ι, innerSL_apply_apply, real_inner_comm]
    rw [this]
    exact (Complex.ofRealCLM.comp (innerSL ℝ (e j))).hasTemperateGrowth
  have hsym (j : Fin d) : (sym j).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).smul (hι j)
  have hderiv (j : Fin d) :
      𝓕 (∂_{e j} (Lp.toTemperedDistribution (g j))) =
        -smulLeftCLM ℂ (sym j) (Lp.toTemperedDistribution (𝓕 (g j) : L²ᵥ)) := by
    rw [fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq, smulLeftCLM_smul (hι j),
      smul_apply, neg_smul, neg_neg]
  have hX : (2 * (Real.pi : ℂ) * Complex.I) •
      smulLeftCLM ℂ (fun v : Vel d => (⟪v, k⟫ : ℂ)) (Lp.toTemperedDistribution f) =
      Lp.toTemperedDistribution g₀ + ∑ j, ∂_{e j} (Lp.toTemperedDistribution (g j)) -
        c • Lp.toTemperedDistribution f := by
    rw [h, show c = 2 * (Real.pi : ℂ) * τ * Complex.I by simp only [c]; push_cast; ring]
    abel
  have hcalc : ∂_{k} (Lp.toTemperedDistribution (𝓕 f : L²ᵥ)) =
      Lp.toTemperedDistribution (c • (𝓕 f : L²ᵥ) - (𝓕 g₀ : L²ᵥ)) +
        ∑ j, smulLeftCLM ℂ (sym j) (Lp.toTemperedDistribution (𝓕 (g j) : L²ᵥ)) := by
    have hlin : Lp.toTemperedDistribution (c • (𝓕 f : L²ᵥ) - (𝓕 g₀ : L²ᵥ)) =
        c • Lp.toTemperedDistribution (𝓕 f : L²ᵥ) - Lp.toTemperedDistribution (𝓕 g₀ : L²ᵥ) := by
      change Lp.toTemperedDistributionCLM ℂ volume 2 (c • (𝓕 f : L²ᵥ) - (𝓕 g₀ : L²ᵥ)) = _
      rw [map_sub, map_smul]
      rfl
    rw [hlin, ← Lp.fourier_toTemperedDistribution_eq f, ← Lp.fourier_toTemperedDistribution_eq g₀,
      lineDerivOp_fourier_eq, neg_smul, hX]
    let T : 𝓢'(Vel d, ℂ) →L[ℂ] 𝓢'(Vel d, ℂ) := fourierCLM ℂ _
    have hderiv' (j : Fin d) : T (∂_{e j} (Lp.toTemperedDistribution (g j))) =
        -smulLeftCLM ℂ (sym j) (Lp.toTemperedDistribution (𝓕 (g j) : L²ᵥ)) := hderiv j
    show T _ = c • T _ - T _ + _
    simp only [map_neg, map_sub, map_add, map_smul, map_sum, hderiv', Finset.sum_neg_distrib]
    abel
  have hweak := hasWeakLineDeriv_of_lineDerivOp_eq_add_sum hsym hcalc
  refine hweak.congr_ae Filter.EventuallyEq.rfl ?_
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  filter_upwards [Lp.coeFn_sub (c • (𝓕 f : L²ᵥ)) (𝓕 g₀ : L²ᵥ),
    Lp.coeFn_smul c (𝓕 f : L²ᵥ)] with η hη hη'
  simp only [Pi.sub_apply] at hη
  rw [hη, hη']
  simp only [sym, ι, e, Pi.smul_apply, smul_eq_mul, c, EuclideanSpace.inner_basisFun_real]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-! ### The frequency-shift estimate with a locally bounded derivative -/

/-- The unscaled estimate. The shift error on the ball `‖η‖ < R` only sees the weak derivative on
the ball `‖η‖ < 3R`, where a bound `P₀ + ‖η‖² P₁` is at most `P₀ + 9R² P₁`. -/
theorem lintegral_enorm_sq_le_velocityFrequencyEnergy_add_localDeriv
    {F D : Vel d → ℂ} {P₀ P₁ : Vel d → ℝ≥0∞} {k : Vel d} {R : ℝ≥0} {s t : ℝ}
    (hs : 0 ≤ s) (hR : R ≠ 0) (ht : ‖t • k‖₊ = 2 * R) (hF : Measurable F)
    (hP₁ : Measurable P₁) (hFD : HasWeakLineDeriv volume ⊤ F k D)
    (hD : ∀ᵐ η ∂volume, ‖D η‖ₑ ^ 2 ≤ P₀ η + ‖η‖ₑ ^ 2 * P₁ η) :
    ∫⁻ η, ‖F η‖ₑ ^ 2 ≤
      3 * ((R : ℝ≥0∞) ^ (2 * s))⁻¹ * velocityFrequencyEnergy s F +
        2 * ‖t‖ₑ ^ 2 * ((∫⁻ η, P₀ η) + 9 * (R : ℝ≥0∞) ^ 2 * ∫⁻ η, P₁ η) := by
  let Ω : TopologicalSpace.Opens (Vel d) := ⟨Metric.ball 0 (3 * R), Metric.isOpen_ball⟩
  let A : Set (Vel d) := Metric.ball 0 R
  have htk : ‖t • k‖ = 2 * R := by
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ)) ht
  have hA : ∀ x ∈ A, ∀ σ ∈ Set.Icc (0 : ℝ) 1, x + σ • (t • k) ∈ Ω := by
    intro x hx σ hσ
    change x + σ • (t • k) ∈ Metric.ball (0 : Vel d) (3 * R)
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖x + σ • (t • k)‖ ≤ ‖x‖ + σ * ‖t • k‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hσ.1]
      _ < R + 1 * (2 * R) := add_lt_add_of_lt_of_le hx
          (by rw [htk]; exact mul_le_mul_of_nonneg_right hσ.2 (by positivity))
      _ = 3 * R := by ring
  have hweak : HasWeakLineDeriv volume Ω F (t • k) (t • D) :=
    (hFD.smul_direction t).mono le_top
  have hdiff := hweak.eLpNorm_sub_comp_add_le hA (p := 2) (by norm_num)
  have hΩm : MeasurableSet (Ω : Set (Vel d)) := Metric.isOpen_ball.measurableSet
  have hΩ : ∫⁻ η in Ω, ‖D η‖ₑ ^ 2 ≤ (∫⁻ η, P₀ η) + 9 * (R : ℝ≥0∞) ^ 2 * ∫⁻ η, P₁ η := by
    calc ∫⁻ η in Ω, ‖D η‖ₑ ^ 2 ≤ ∫⁻ η in Ω, P₀ η + 9 * (R : ℝ≥0∞) ^ 2 * P₁ η := by
          refine lintegral_mono_ae ((ae_restrict_iff' hΩm).2 ?_)
          filter_upwards [hD] with η hη hηΩ
          refine hη.trans ?_
          gcongr
          have hlt : ‖η‖₊ < 3 * R := by
            have h' : ‖η‖ < 3 * R := mem_ball_zero_iff.mp hηΩ
            exact_mod_cast h'
          calc ‖η‖ₑ ^ 2 ≤ ((3 * R : ℝ≥0) : ℝ≥0∞) ^ 2 := by
                gcongr
                exact_mod_cast hlt.le
            _ = 9 * (R : ℝ≥0∞) ^ 2 := by push_cast; ring
      _ ≤ ∫⁻ η, P₀ η + 9 * (R : ℝ≥0∞) ^ 2 * P₁ η := setLIntegral_le_lintegral _ _
      _ = _ := by
        rw [lintegral_add_right _ (hP₁.const_mul _), lintegral_const_mul _ hP₁]
  have hDm : AEStronglyMeasurable (t • D) (volume.restrict Ω) := hweak.2.1.aestronglyMeasurable
  have hFm : AEStronglyMeasurable (fun η => F (η + t • k) - F η) (volume.restrict A) :=
    ((hF.comp (measurable_add_const _)).sub hF).aestronglyMeasurable
  have hsq : ∫⁻ η in A, ‖F (η + t • k) - F η‖ₑ ^ 2 ≤
      ‖t‖ₑ ^ 2 * ∫⁻ η in Ω, ‖D η‖ₑ ^ 2 := by
    calc ∫⁻ η in A, ‖F (η + t • k) - F η‖ₑ ^ 2
        = eLpNorm (fun η => F (η + t • k) - F η) 2 (volume.restrict A) ^ 2 :=
          by rw [← eLpNormWithoutMeasurability_eq hFm, eLpNorm_two_sq]
      _ ≤ eLpNorm (t • D) 2 (volume.restrict Ω) ^ 2 := by gcongr
      _ = ∫⁻ η in Ω, ‖(t • D) η‖ₑ ^ 2 := by
        rw [← eLpNormWithoutMeasurability_eq hDm, eLpNorm_two_sq]
      _ = _ := by
        simp only [Pi.smul_apply, enorm_smul, mul_pow]
        exact lintegral_const_mul' _ _ (by simp)
  let Dsh : Vel d → ℝ≥0∞ := A.indicator fun η => ‖F (η + t • k) - F η‖ₑ ^ 2
  have hDsh : Measurable Dsh :=
    (((hF.comp (measurable_id.add_const _)).sub hF).enorm.pow_const 2).indicator
      measurableSet_ball
  have hshift : ∀ᵐ η ∂volume, ‖η‖₊ < R →
      ‖F η‖ₑ ^ 2 ≤ 2 * (‖F (η + t • k)‖ₑ ^ 2 + Dsh η) := by
    refine Filter.Eventually.of_forall fun η hη => ?_
    have hηA : η ∈ A := by
      rw [mem_ball_zero_iff]
      exact_mod_cast hη
    simpa only [Dsh, Set.indicator_of_mem hηA] using enorm_sq_le_two_mul_add (F η) (F (η + t • k))
  have h := lintegral_enorm_sq_le_velocityFrequencyEnergy_add_shiftError_of_lt hs hR ht.ge hF
    hDsh hshift
  rw [lintegral_indicator measurableSet_ball] at h
  refine h.trans ?_
  rw [mul_assoc 2]
  gcongr
  exact hsq.trans (by gcongr)

/-- The prescribed choice of scale gives simultaneous bounds on the two coefficients and fixes
their product. -/
private theorem coefficients_of_scale {K b : ℝ≥0} {s : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) :
    let R : ℝ≥0 := b * K ^ (1 / (2 + s))
    let t : ℝ≥0 := 2 * R / K
    K ^ (2 * (s / (2 + s))) * t ^ 2 ≤ 4 * b ^ 2 ∧
      K ^ (2 * (s / (2 + s))) * t ^ 2 * R ^ 2 = 4 * b ^ 4 := by
  intro R t
  have h2s : 0 < 2 + s := by positivity
  have hK0 : K ≠ 0 := (zero_lt_one.trans_le hK).ne'
  set κ : ℝ≥0 := K ^ (1 / (2 + s)) with hκ
  have hκ0 : κ ≠ 0 := (NNReal.rpow_pos (pos_iff_ne_zero.mpr hK0)).ne'
  have hpow (n : ℕ) : K ^ (2 * (s / (2 + s))) * κ ^ n = K ^ ((2 * s + n) / (2 + s)) := by
    rw [hκ, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_add hK0]
    congr 1
    field_simp
  have ht2 : t ^ 2 = 4 * b ^ 2 * κ ^ 2 / K ^ 2 := by
    simp only [t, R, div_pow, mul_pow]
    ring
  constructor
  · rw [ht2, mul_div_assoc', show K ^ (2 * (s / (2 + s))) * (4 * b ^ 2 * κ ^ 2) =
      4 * b ^ 2 * (K ^ (2 * (s / (2 + s))) * κ ^ 2) by ring, hpow,
      div_le_iff₀ (pow_pos (pos_iff_ne_zero.mpr hK0) 2)]
    gcongr
    rw [← NNReal.rpow_natCast]
    exact NNReal.rpow_le_rpow_of_exponent_le hK (by
      rw [div_le_iff₀ h2s]
      push_cast
      linarith)
  · rw [ht2, show R ^ 2 = b ^ 2 * κ ^ 2 from mul_pow _ _ _,
      show K ^ (2 * (s / (2 + s))) * (4 * b ^ 2 * κ ^ 2 / K ^ 2) * (b ^ 2 * κ ^ 2) =
        4 * b ^ 4 * (K ^ (2 * (s / (2 + s))) * κ ^ 4) / K ^ 2 by ring, hpow,
      show (2 * s + ((4 : ℕ) : ℝ)) / (2 + s) = ((2 : ℕ) : ℝ) by field_simp; push_cast; ring,
      NNReal.rpow_natCast, mul_div_assoc, div_self (pow_ne_zero _ hK0), mul_one]

/-- The scaled estimate at a frequency `|k| ≥ 1`: with the cutoff `R = b |k| ^ (1 / (2 + s))`,
the spatial weight `|k| ^ (2s / (2 + s))` is absorbed. The gain `s / (2 + s)` is
`β / (m + 1 + β)` of Bouchut's (1.12) with `r = 0`, `m = 1`, `β = s`. -/
theorem spatialFrequencyEnergy_le_velocityFrequencyEnergy_add_localDeriv
    {F D : Vel d → ℂ} {P₀ P₁ : Vel d → ℝ≥0∞} {k : Vel d} {s : ℝ} (hs : 0 ≤ s)
    (hk : 1 ≤ ‖k‖₊) (hF : Measurable F) (hP₁ : Measurable P₁)
    (hFD : HasWeakLineDeriv volume ⊤ F k D)
    (hD : ∀ᵐ η ∂volume, ‖D η‖ₑ ^ 2 ≤ P₀ η + ‖η‖ₑ ^ 2 * P₁ η) {b : ℝ≥0} (hb : b ≠ 0) :
    ‖k‖ₑ ^ (2 * (s / (2 + s))) * ∫⁻ η, ‖F η‖ₑ ^ 2 ≤
      72 * (((b : ℝ≥0∞) ^ (2 * s))⁻¹ * velocityFrequencyEnergy s F +
        (b : ℝ≥0∞) ^ 2 * (∫⁻ η, P₀ η) + (b : ℝ≥0∞) ^ 4 * ∫⁻ η, P₁ η) := by
  let K := ‖k‖₊
  have hK0 : K ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have h2s : 0 < 2 + s := by positivity
  set R : ℝ≥0 := b * K ^ (1 / (2 + s)) with hRdef
  set t : ℝ≥0 := 2 * R / K with htdef
  have hR : R ≠ 0 := mul_ne_zero hb (NNReal.rpow_pos (pos_iff_ne_zero.mpr hK0)).ne'
  have ht : ‖(t : ℝ) • k‖₊ = 2 * R := by
    rw [nnnorm_smul, show ‖(t : ℝ)‖₊ = t from Subtype.ext (abs_of_nonneg t.2)]
    exact div_mul_cancel₀ _ hK0
  have hmain := lintegral_enorm_sq_le_velocityFrequencyEnergy_add_localDeriv hs hR ht hF hP₁ hFD hD
  obtain ⟨h2, h3⟩ := coefficients_of_scale (b := b) hs hk
  set x : ℝ := 2 * (s / (2 + s)) with hxdef
  have hx : 0 ≤ x := by positivity
  have htₑ : ‖(t : ℝ)‖ₑ = (t : ℝ≥0∞) := by
    change ((‖(t : ℝ)‖₊ : ℝ≥0) : ℝ≥0∞) = _
    rw [show ‖(t : ℝ)‖₊ = t from Subtype.ext (abs_of_nonneg t.2)]
  have hkₑ : ‖k‖ₑ ^ x = ((K ^ x : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_rpow_of_nonneg _ hx]
    rfl
  have h1 : ((K ^ x : ℝ≥0) : ℝ≥0∞) * ((R : ℝ≥0∞) ^ (2 * s))⁻¹ =
      ((b : ℝ≥0∞) ^ (2 * s))⁻¹ := by
    have hκ0 : (K : ℝ≥0∞) ^ (1 / (2 + s)) ≠ 0 :=
      (ENNReal.rpow_pos (by exact_mod_cast pos_iff_ne_zero.mpr hK0) ENNReal.coe_ne_top).ne'
    have hκtop : (K : ℝ≥0∞) ^ (1 / (2 + s)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
    have hA : ((K ^ x : ℝ≥0) : ℝ≥0∞) = ((K : ℝ≥0∞) ^ (1 / (2 + s))) ^ (2 * s) := by
      rw [ENNReal.coe_rpow_of_nonneg _ hx, ← ENNReal.rpow_mul]
      congr 1
      rw [hxdef]
      field_simp
    have hA0 : ((K : ℝ≥0∞) ^ (1 / (2 + s))) ^ (2 * s) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hκ0) hκtop).ne'
    have hAtop : ((K : ℝ≥0∞) ^ (1 / (2 + s))) ^ (2 * s) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hκtop
    rw [hA, hRdef, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv (Or.inr hAtop) (Or.inr hA0), mul_left_comm,
      ENNReal.mul_inv_cancel hA0 hAtop, mul_one]
  have h2ₑ : ((K ^ x : ℝ≥0) : ℝ≥0∞) * (t : ℝ≥0∞) ^ 2 ≤ 4 * (b : ℝ≥0∞) ^ 2 := by
    exact_mod_cast h2
  have h3ₑ : ((K ^ x : ℝ≥0) : ℝ≥0∞) * (t : ℝ≥0∞) ^ 2 * (R : ℝ≥0∞) ^ 2 =
      4 * (b : ℝ≥0∞) ^ 4 := by
    exact_mod_cast h3
  set V := velocityFrequencyEnergy s F
  set I₀ := ∫⁻ η, P₀ η
  set I₁ := ∫⁻ η, P₁ η
  rw [hkₑ]
  rw [htₑ] at hmain
  calc ((K ^ x : ℝ≥0) : ℝ≥0∞) * ∫⁻ η, ‖F η‖ₑ ^ 2
      ≤ ((K ^ x : ℝ≥0) : ℝ≥0∞) * (3 * ((R : ℝ≥0∞) ^ (2 * s))⁻¹ * V +
          2 * (t : ℝ≥0∞) ^ 2 * (I₀ + 9 * (R : ℝ≥0∞) ^ 2 * I₁)) := by gcongr
    _ = 3 * (((K ^ x : ℝ≥0) : ℝ≥0∞) * ((R : ℝ≥0∞) ^ (2 * s))⁻¹) * V +
          2 * (((K ^ x : ℝ≥0) : ℝ≥0∞) * (t : ℝ≥0∞) ^ 2) * I₀ +
          18 * (((K ^ x : ℝ≥0) : ℝ≥0∞) * (t : ℝ≥0∞) ^ 2 * (R : ℝ≥0∞) ^ 2) * I₁ := by ring
    _ ≤ 3 * ((b : ℝ≥0∞) ^ (2 * s))⁻¹ * V + 2 * (4 * (b : ℝ≥0∞) ^ 2) * I₀ +
          18 * (4 * (b : ℝ≥0∞) ^ 4) * I₁ := by
      rw [h1, h3ₑ]
      gcongr
    _ ≤ 72 * (((b : ℝ≥0∞) ^ (2 * s))⁻¹ * V) + 72 * ((b : ℝ≥0∞) ^ 2 * I₀) +
          72 * ((b : ℝ≥0∞) ^ 4 * I₁) := by
      rw [mul_assoc 3, ← mul_assoc 2, ← mul_assoc 18, mul_assoc (2 * 4), mul_assoc (18 * 4)]
      gcongr <;> norm_num
    _ = _ := by ring

/-! ### The mode estimate -/

/-- The Fourier symbol of `g₀ + div_v g`: `|z₀ + ∑ⱼ 2πi ηⱼ zⱼ|² ≤ 2|z₀|² + 128 |η|² ∑ⱼ |zⱼ|²`. -/
private theorem enorm_sq_divSourceSymbol_le (z₀ : ℂ) (z : Fin d → ℂ) (η : Vel d) :
    ‖z₀ + ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (η j : ℂ) * z j‖ₑ ^ 2 ≤
      2 * ‖z₀‖ₑ ^ 2 + ‖η‖ₑ ^ 2 * (128 * ∑ j, ‖z j‖ₑ ^ 2) := by
  set w := ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (η j : ℂ) * z j
  set S := ∑ j, |η j| * ‖z j‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hw : ‖w‖ ≤ 2 * Real.pi * S := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    ring
  have hCS : S ^ 2 ≤ ‖η‖ ^ 2 * ∑ j, ‖z j‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |η j|) fun j => ‖z j‖
    rwa [EuclideanSpace.norm_sq_eq η, show ∑ j, ‖η j‖ ^ 2 = ∑ j, |η j| ^ 2 from
      Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs]]
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  have hsum : 0 ≤ ∑ j, ‖z j‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have hw2 : ‖w‖ ^ 2 ≤ 64 * (‖η‖ ^ 2 * ∑ j, ‖z j‖ ^ 2) := by
    calc ‖w‖ ^ 2 ≤ (2 * Real.pi * S) ^ 2 := by gcongr
      _ = 4 * Real.pi ^ 2 * S ^ 2 := by ring
      _ ≤ 4 * 16 * (‖η‖ ^ 2 * ∑ j, ‖z j‖ ^ 2) := by gcongr
      _ = _ := by norm_num
  have hreal : ‖z₀ + w‖ ^ 2 ≤ 2 * ‖z₀‖ ^ 2 + ‖η‖ ^ 2 * (128 * ∑ j, ‖z j‖ ^ 2) := by
    have h := norm_add_le z₀ w
    nlinarith [sq_nonneg (‖z₀‖ - ‖w‖), norm_nonneg (z₀ + w), norm_nonneg z₀, norm_nonneg w]
  have hofReal := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity] at hofReal
  simpa only [ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_ofNat] using hofReal

/-- **Bouchut's Theorem 1.3 at one mode** (`p = 2`, `r = 0`, `m = 1`, `β = s`): at a spatial
frequency `|k| ≥ 1` and any scale `b > 0`,
`|k| ^ (2s/(2+s)) ‖f‖² ≤ C (b ^ (-2s) ‖|η|^s 𝓕f‖² + b² ‖g₀‖² + b⁴ ∑ⱼ ‖gⱼ‖²)`.
The time frequency `τ` is arbitrary. -/
theorem IsWeakDivSourceTransportMode.spatialFrequencyEnergy_le {τ : ℝ} {k : Vel d}
    {f g₀ : L²ᵥ} {g : Fin d → L²ᵥ} (h : IsWeakDivSourceTransportMode τ k f g₀ g)
    {s : ℝ} (hs : 0 ≤ s) (hk : 1 ≤ ‖k‖₊) {b : ℝ≥0} (hb : b ≠ 0) :
    ‖k‖ₑ ^ (2 * (s / (2 + s))) * ‖f‖ₑ ^ 2 ≤
      9216 * (((b : ℝ≥0∞) ^ (2 * s))⁻¹ * velocityFrequencyEnergy s (𝓕 f : L²ᵥ) +
        (b : ℝ≥0∞) ^ 2 * ‖g₀‖ₑ ^ 2 + (b : ℝ≥0∞) ^ 4 * ∑ j, ‖g j‖ₑ ^ 2) := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  obtain ⟨F, G, hF, hFG, hnormF, hnormG⟩ :=
    exists_hasWeakLineDeriv_of_imaginary_transport hk0
      (Lp.stronglyMeasurable (𝓕 f : L²ᵥ)).measurable h.hasWeakLineDeriv_fourier
  have hm (u : L²ᵥ) : Measurable fun η => ‖(𝓕 u : L²ᵥ) η‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable _).measurable.enorm.pow_const 2
  have hPl (u : L²ᵥ) : ∫⁻ η, ‖(𝓕 u : L²ᵥ) η‖ₑ ^ 2 = ‖u‖ₑ ^ 2 := by
    rw [lintegral_enorm_fourier_sq, lintegral_enorm_sq_eq_enorm_sq]
  let P₀ : Vel d → ℝ≥0∞ := fun η => 2 * ‖(𝓕 g₀ : L²ᵥ) η‖ₑ ^ 2
  let P₁ : Vel d → ℝ≥0∞ := fun η => 128 * ∑ j, ‖(𝓕 (g j) : L²ᵥ) η‖ₑ ^ 2
  have hP₁m : Measurable P₁ := measurable_const.mul (Finset.measurable_sum _ fun j _ => hm _)
  have hD : ∀ᵐ η ∂volume, ‖G η‖ₑ ^ 2 ≤ P₀ η + ‖η‖ₑ ^ 2 * P₁ η :=
    Filter.Eventually.of_forall fun η => by
      rw [hnormG]
      exact enorm_sq_divSourceSymbol_le _ _ η
  have hmode := spatialFrequencyEnergy_le_velocityFrequencyEnergy_add_localDeriv hs hk hF hP₁m
    hFG hD hb
  have hV : velocityFrequencyEnergy s F = velocityFrequencyEnergy s (𝓕 f : L²ᵥ) := by
    simp only [velocityFrequencyEnergy, hnormF]
  have hFn : ∫⁻ η, ‖F η‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
    simp only [hnormF]
    exact hPl f
  have hP₀ : ∫⁻ η, P₀ η = 2 * ‖g₀‖ₑ ^ 2 := by
    rw [lintegral_const_mul _ (hm _), hPl]
  have hP₁ : ∫⁻ η, P₁ η = 128 * ∑ j, ‖g j‖ₑ ^ 2 := by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm _),
      lintegral_finsetSum _ fun j _ => hm _]
    simp only [hPl]
  rw [hV, hFn, hP₀, hP₁] at hmode
  refine hmode.trans ?_
  set X := ((b : ℝ≥0∞) ^ (2 * s))⁻¹ * velocityFrequencyEnergy s (𝓕 f : L²ᵥ)
  calc 72 * (X + (b : ℝ≥0∞) ^ 2 * (2 * ‖g₀‖ₑ ^ 2) +
        (b : ℝ≥0∞) ^ 4 * (128 * ∑ j, ‖g j‖ₑ ^ 2))
      = 72 * X + 144 * ((b : ℝ≥0∞) ^ 2 * ‖g₀‖ₑ ^ 2) +
          9216 * ((b : ℝ≥0∞) ^ 4 * ∑ j, ‖g j‖ₑ ^ 2) := by ring
    _ ≤ 9216 * X + 9216 * ((b : ℝ≥0∞) ^ 2 * ‖g₀‖ₑ ^ 2) +
          9216 * ((b : ℝ≥0∞) ^ 4 * ∑ j, ‖g j‖ₑ ^ 2) := by gcongr <;> norm_num
    _ = _ := by ring

end KineticTheory.AveragingLemma

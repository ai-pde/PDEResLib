import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# The Fourier representation of `H^s`

For a complex Hilbert space `F`, the Bessel potential space `H^s(E; F) = H^{s,2}(E; F)`
(`PDEResLib.BesselPotentialSpace`, built on Mathlib's `MemSobolev`) is described on the Fourier
side, with Mathlib's Fourier transform `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`:

`‖u‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕u(ξ)‖² dξ`.

This is a theorem about the single definition of `H^s`, in two forms.

## Main results

* **`L²` form.** `BesselPotentialSpace.weightedFourier u ∈ L²(E; F)` is `⟨ξ⟩^s 𝓕u`
  (`smulLeftCLM_fourier_toDistribution`), and `u ↦ ⟨ξ⟩^s 𝓕u` is a linear isometric equivalence
  `H^s(E; F) ≃ₗᵢ[ℂ] L²(E; F)` (`BesselPotentialSpace.weightedFourierₗᵢ`). Hence
  `‖u‖ = ‖⟨ξ⟩^s 𝓕u‖_{L²}` and `⟪u, v⟫ = ⟪⟨ξ⟩^s 𝓕u, ⟨ξ⟩^s 𝓕v⟫_{L²}`.
* **Weighted form.** `𝓕u` is itself a function, `BesselPotentialSpace.fourierRep u`, in
  `L²(E, (1 + ‖ξ‖²)^s dξ; F)` (`PDEResLib.hsMeasure E s`):
  `𝓕u(φ) = ∫ φ(ξ) • fourierRep u ξ dξ` for every Schwartz `φ` (`fourier_apply_eq_integral`, with
  the integrand integrable by `integrable_smul_fourierRep`), and
  `u ↦ 𝓕u` is a linear isometric equivalence `H^s(E; F) ≃ₗᵢ[ℂ] L²((1 + ‖ξ‖²)^s dξ; F)`
  (`BesselPotentialSpace.fourierRepₗᵢ`).
* **Uniqueness.** `fourierRep u` is the unique locally integrable function representing `𝓕u`
  (`BesselPotentialSpace.fourierRep_ae_eq_of_fourier_apply_eq_integral`); in particular it does not
  depend on the order (`BesselPotentialSpace.fourierRep_ae_eq`).
* **Fourier multipliers.** `𝓕v = g • 𝓕u` as distributions, for `u ∈ H^s`, `v ∈ H^t` and `g` of
  temperate growth, gives `fourierRep v = g • fourierRep u` a.e.
  (`BesselPotentialSpace.fourierRep_ae_eq_of_fourier_eq`, `weightedFourier_ae_eq_of_fourier_eq`).
* **Fourier characterization.** `PDEResLib.memSobolev_two_iff_lintegral`: `u ∈ H^s` iff `𝓕u` is a
  locally integrable function `g` with `∫ (1 + ‖ξ‖²)^s ‖g(ξ)‖² dξ < ∞`
  (`memSobolev_of_fourier_apply_eq_integral`, `toDistribution_fourierRepₗᵢ_symm`).
* The measure `hsMeasure E s = (1 + ‖ξ‖²)^s dξ`: integrals (`lintegral_hsMeasure`), `L²` norms
  (`eLpNorm_two_hsMeasure`, `memLp_hsMeasure_iff`), null sets (`ae_hsMeasure_iff`), and the
  instances (locally finite, positive on open sets, of temperate growth).

## Implementation notes

The `L²` form is Plancherel (`MeasureTheory.Lp.fourierTransformₗᵢ`) applied to `J^s u`, together
with Mathlib's `fourier_besselPotential_eq_smulLeftCLM_fourier_apply`. The weighted form composes
it with the multiplication by `⟨ξ⟩^{-s} = (1 + ‖ξ‖²)^{-s/2}`, a linear isometric equivalence
`L²(dξ) ≃ L²((1 + ‖ξ‖²)^s dξ)` (`PDEResLib.weightMulₗᵢ`).
-/

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The weight `(1 + ‖ξ‖²)^s` -/

section WeightFun

variable {E : Type*} [NormedAddCommGroup E]

/-- The multiplier `⟨ξ⟩^{-s} = (1 + ‖ξ‖²)^{-s/2}`, as a complex scalar. -/
def weightInv (s : ℝ) (ξ : E) : ℂ := (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)

/-- `weightInv (E := E) s` is continuous. -/
theorem continuous_weightInv (s : ℝ) : Continuous (weightInv (E := E) s) :=
  Complex.continuous_ofReal.comp <| (continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun ξ ↦ Or.inl (show (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0 by positivity)

/-- `weightInv s ξ` is nonzero. -/
theorem weightInv_ne_zero (s : ℝ) (ξ : E) : weightInv s ξ ≠ 0 := by
  unfold weightInv
  exact_mod_cast (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- `(1 + ‖ξ‖²)^s ‖⟨ξ⟩^{-s}‖² = 1`. -/
theorem ofReal_mul_enorm_weightInv_sq (s : ℝ) (ξ : E) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖weightInv s ξ‖ₑ ^ 2 = 1 := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have h : (1 + ‖ξ‖ ^ 2) ^ s * ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ 2 = (1 : ℝ) := by
    rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos]
    ring_nf
    exact Real.rpow_zero _
  rw [weightInv, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hpos _), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), h, ENNReal.ofReal_one]

/-- `fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s` is continuous. -/
theorem continuous_one_add_norm_sq_rpow (s : ℝ) : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
    Or.inl (show (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0 by positivity)

/-- `(1 + ‖ξ‖²)^s ≤ (1 + ‖ξ‖)^{2 max(s, 0)}`. -/
theorem one_add_norm_sq_rpow_le_one_add_norm_rpow (s : ℝ) (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ s ≤ (1 + ‖ξ‖) ^ (2 * max s 0) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs, mul_zero, Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖]) hs
  · rw [max_eq_left hs.le]
    have h1 : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ (2 : ℕ) := by nlinarith [norm_nonneg ξ]
    calc (1 + ‖ξ‖ ^ 2) ^ s ≤ ((1 + ‖ξ‖) ^ (2 : ℕ)) ^ s :=
          Real.rpow_le_rpow (by positivity) h1 hs.le
      _ = (1 + ‖ξ‖) ^ (2 * s) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num

end WeightFun

section Weight

variable (E) in
/-- The measure `(1 + ‖ξ‖²)^s dξ` on the frequency side; `H^s` is isometric to
`Lp F 2 (hsMeasure E s)` by the Fourier transform (`BesselPotentialSpace.fourierRepₗᵢ`). -/
def hsMeasure (s : ℝ) : Measure E :=
  volume.withDensity fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)

/-- The Bessel-weighted Fourier measure is absolutely continuous with respect to volume. -/
theorem hsMeasure_absolutelyContinuous (s : ℝ) : hsMeasure E s ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Volume is absolutely continuous with respect to the Bessel-weighted Fourier measure. -/
theorem absolutelyContinuous_hsMeasure (s : ℝ) : (volume : Measure E) ≪ hsMeasure E s :=
  withDensity_absolutelyContinuous' (by fun_prop) <| Filter.Eventually.of_forall fun ξ ↦ by
    simpa using Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2) s

/-- `hsMeasure E 0` is Lebesgue measure. -/
theorem hsMeasure_zero : hsMeasure E 0 = volume := by
  simp [hsMeasure]

/-- `hsMeasure E s` and Lebesgue measure have the same null sets. -/
theorem ae_hsMeasure_iff (s : ℝ) {P : E → Prop} :
    (∀ᵐ ξ ∂hsMeasure E s, P ξ) ↔ ∀ᵐ ξ, P ξ :=
  ⟨fun h ↦ (absolutelyContinuous_hsMeasure s).ae_le h,
    fun h ↦ (hsMeasure_absolutelyContinuous s).ae_le h⟩

/-- `(1 + ‖ξ‖²)^s dξ ≥ dξ` for `s ≥ 0`. -/
theorem volume_le_hsMeasure {s : ℝ} (hs : 0 ≤ s) : (volume : Measure E) ≤ hsMeasure E s := by
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure E))]
  refine withDensity_mono (ae_of_all _ fun ξ ↦ ?_)
  rw [Pi.one_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖]) hs)

/-- Integrals for `hsMeasure`: `∫ g d(hsMeasure s) = ∫ (1 + ‖ξ‖²)^s g(ξ) dξ` (no measurability
assumption on `g`). -/
theorem lintegral_hsMeasure (s : ℝ) (g : E → ℝ≥0∞) :
    ∫⁻ ξ, g ξ ∂hsMeasure E s = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * g ξ := by
  rw [hsMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- The `L²((1 + ‖ξ‖²)^s dξ)` norm of a function: `(∫ (1 + ‖ξ‖²)^s ‖G(ξ)‖² dξ)^{1/2}`. -/
theorem eLpNorm_two_hsMeasure (s : ℝ) {G : E → F} (hG : AEStronglyMeasurable G volume) :
    eLpNorm G 2 (hsMeasure E s) =
      (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖G ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hG.mono_ac (hsMeasure_absolutelyContinuous s)), lintegral_hsMeasure]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- `MemLp G 2 (hsMeasure E s)` is the finiteness of `∫ (1 + ‖ξ‖²)^s ‖G(ξ)‖² dξ`. -/
theorem memLp_hsMeasure_iff {s : ℝ} {G : E → F} (hG : AEStronglyMeasurable G volume) :
    MemLp G 2 (hsMeasure E s) ↔
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖G ξ‖ₑ ^ 2 < ⊤ := by
  rw [← lintegral_hsMeasure]
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  simpa using eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (hG.mono_ac (hsMeasure_absolutelyContinuous s))

/-- `hsMeasure E s` is locally finite. -/
instance hsMeasure.instIsLocallyFiniteMeasure (s : ℝ) :
    IsLocallyFiniteMeasure (hsMeasure E s) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_one_add_norm_sq_rpow s)

/-- The weighted Fourier measure gives positive measure to every nonempty open set. -/
instance hsMeasure.instIsOpenPosMeasure (s : ℝ) : (hsMeasure E s).IsOpenPosMeasure :=
  ⟨fun _U hU hne h0 ↦ hU.measure_ne_zero volume hne (absolutelyContinuous_hsMeasure s h0)⟩

/-- The measure `(1 + ‖ξ‖²)^s dξ` has temperate growth. -/
instance hsMeasure.instHasTemperateGrowth (s : ℝ) : (hsMeasure E s).HasTemperateGrowth := by
  set n : ℕ := ⌈2 * max s 0⌉₊ + Module.finrank ℝ E + 1 with hn
  refine ⟨⟨n, ?_⟩⟩
  rw [hsMeasure,
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hw : ∀ ξ : E, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)).toReal = (1 + ‖ξ‖ ^ 2) ^ s :=
    fun ξ ↦ ENNReal.toReal_ofReal (by positivity)
  simp_rw [hw]
  have hr : (Module.finrank ℝ E : ℝ) < (n : ℝ) - 2 * max s 0 := by
    rw [hn]
    push_cast
    linarith [Nat.le_ceil (2 * max s 0)]
  refine (integrable_one_add_norm (E := E) (μ := volume) hr).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact (((continuous_const.add continuous_norm).rpow_const fun ξ ↦
      Or.inl (show (1 : ℝ) + ‖ξ‖ ≠ 0 by positivity)).mul
      (continuous_one_add_norm_sq_rpow s)).aestronglyMeasurable
  · have h0 : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + ‖ξ‖) ^ (-(n : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ s
        ≤ (1 + ‖ξ‖) ^ (-(n : ℝ)) * (1 + ‖ξ‖) ^ (2 * max s 0) :=
          mul_le_mul_of_nonneg_left (one_add_norm_sq_rpow_le_one_add_norm_rpow s ξ)
            (by positivity)
      _ = (1 + ‖ξ‖) ^ (-((n : ℝ) - 2 * max s 0)) := by
          rw [← Real.rpow_add h0]
          congr 1
          ring

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
/-- `∫ ‖⟨ξ⟩^{-s} f‖² (1 + ‖ξ‖²)^s dξ = ∫ ‖f‖² dξ`. -/
theorem lintegral_weightInv_smul [NormedSpace ℂ F]
    (s : ℝ) {f : E → F} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ ξ, ‖weightInv s ξ • f ξ‖ₑ ^ 2 ∂hsMeasure E s = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  rw [hsMeasure, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)
    (g := fun ξ ↦ ‖weightInv s ξ • f ξ‖ₑ ^ 2)
    (((continuous_weightInv s).aestronglyMeasurable.smul hf).eNorm.pow_const 2)]
  refine lintegral_congr fun ξ ↦ ?_
  simp only [Pi.mul_apply, eNorm_smul, mul_pow, ← mul_assoc, ofReal_mul_enorm_weightInv_sq, one_mul]

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
/-- The `L²` norm of `⟨ξ⟩^{-s} f` for `hsMeasure s` is the `L²` norm of `f`. -/
theorem eLpNorm_weightInv_smul [NormedSpace ℂ F]
    (s : ℝ) {f : E → F} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun ξ ↦ weightInv s ξ • f ξ) 2 (hsMeasure E s) = eLpNorm f 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ ↦ weightInv s ξ • f ξ) (hsMeasure E s) :=
    ((continuous_weightInv s).aestronglyMeasurable.smul hf).mono_ac
      (hsMeasure_absolutelyContinuous s)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [lintegral_weightInv_smul s hf]

omit [CompleteSpace F] in
/-- If `f` belongs to $L^2$ with respect to `volume`, then the map `fun ξ ↦ weightInv s ξ • f ξ`
belongs to $L^2$ with respect to `hsMeasure E s`. -/
theorem memLp_weightInv_smul (s : ℝ) {f : E → F} (hf : MemLp f 2 volume) :
    MemLp (fun ξ ↦ weightInv s ξ • f ξ) 2 (hsMeasure E s) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_weightInv_smul s hf.aestronglyMeasurable]
  exact hf.eLpNorm_lt_top

omit [CompleteSpace F] in
/-- Conversely, `⟨ξ⟩^{s} h ∈ L²(dξ)` for `h ∈ L²(hsMeasure s)`. -/
theorem memLp_weightInv_inv_smul (s : ℝ) {h : E → F} (hh : MemLp h 2 (hsMeasure E s)) :
    MemLp (fun ξ ↦ (weightInv s ξ)⁻¹ • h ξ) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ ↦ (weightInv s ξ)⁻¹ • h ξ) volume :=
    (((continuous_weightInv s).inv₀ (weightInv_ne_zero s)).aestronglyMeasurable.smul
      (hh.aestronglyMeasurable.mono_ac (absolutelyContinuous_hsMeasure s)))
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  rw [← eLpNorm_weightInv_smul s hm]
  refine (eLpNorm_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)).trans_lt hh.eLpNorm_lt_top
  simp [smul_smul, mul_inv_cancel₀ (weightInv_ne_zero s ξ)]

variable (E F) in
/-- Multiplication by `⟨ξ⟩^{-s}`: a linear isometric equivalence
`L²(E; F) ≃ₗᵢ[ℂ] L²((1 + ‖ξ‖²)^s dξ; F)`. -/
def weightMulₗᵢ (s : ℝ) :
    Lp F 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp F 2 (hsMeasure E s) where
  toFun g := (memLp_weightInv_smul s (Lp.memLp g)).toLp _
  invFun h := (memLp_weightInv_inv_smul s (Lp.memLp h)).toLp _
  map_add' g g' := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_weightInv_smul s (Lp.memLp (g + g'))),
      MemLp.coeFn_toLp (memLp_weightInv_smul s (Lp.memLp g)),
      MemLp.coeFn_toLp (memLp_weightInv_smul s (Lp.memLp g')),
      Lp.coeFn_add ((memLp_weightInv_smul s (Lp.memLp g)).toLp _)
        ((memLp_weightInv_smul s (Lp.memLp g')).toLp _),
      (hsMeasure_absolutelyContinuous s).ae_le (Lp.coeFn_add g g')]
      with ξ h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, smul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_weightInv_smul s (Lp.memLp (c • g))),
      MemLp.coeFn_toLp (memLp_weightInv_smul s (Lp.memLp g)),
      Lp.coeFn_smul c ((memLp_weightInv_smul s (Lp.memLp g)).toLp _),
      (hsMeasure_absolutelyContinuous s).ae_le (Lp.coeFn_smul c g)]
      with ξ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_comm]
  left_inv g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_weightInv_inv_smul s
        (Lp.memLp ((memLp_weightInv_smul s (Lp.memLp g)).toLp _))),
      (absolutelyContinuous_hsMeasure s).ae_le
        (MemLp.coeFn_toLp (memLp_weightInv_smul s (Lp.memLp g)))] with ξ h1 h2
    rw [h1, h2, smul_smul, inv_mul_cancel₀ (weightInv_ne_zero s ξ), one_smul]
  right_inv h := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_weightInv_smul s
        (Lp.memLp ((memLp_weightInv_inv_smul s (Lp.memLp h)).toLp _))),
      (hsMeasure_absolutelyContinuous s).ae_le
        (MemLp.coeFn_toLp (memLp_weightInv_inv_smul s (Lp.memLp h)))] with ξ h1 h2
    rw [h1, h2, smul_smul, mul_inv_cancel₀ (weightInv_ne_zero s ξ), one_smul]
  norm_map' g := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
    rw [eLpNorm_weightInv_smul s (Lp.memLp g).aestronglyMeasurable, Lp.norm_def]

omit [CompleteSpace F] in
/-- `weightMulₗᵢ E F s g` agrees with the map `fun ξ ↦ weightInv s ξ • g ξ` almost everywhere
with respect to `hsMeasure E s`. -/
theorem coeFn_weightMulₗᵢ (s : ℝ) (g : Lp F 2 (volume : Measure E)) :
    weightMulₗᵢ E F s g =ᵐ[hsMeasure E s] fun ξ ↦ weightInv s ξ • g ξ :=
  MemLp.coeFn_toLp (memLp_weightInv_smul s (Lp.memLp g))

end Weight

namespace BesselPotentialSpace

variable {s : ℝ}

/-! ### The `L²` form: `⟨ξ⟩^s 𝓕u ∈ L²` -/

section L2Form

/-- `⟨ξ⟩^s 𝓕u = (1 + ‖ξ‖²)^{s/2} 𝓕u` for `u ∈ H^s`, as an `L²` function: the `L²` Fourier
transform of the Bessel potential `J^s u`. -/
def weightedFourier (u : BesselPotentialSpace E F s 2) : Lp F 2 (volume : Measure E) :=
  𝓕 (besselLp u)

/-- **`⟨ξ⟩^s 𝓕u = weightedFourier u`** as tempered distributions. -/
theorem smulLeftCLM_fourier_toDistribution (u : BesselPotentialSpace E F s 2) :
    smulLeftCLM F (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ)) (𝓕 u.toDistribution) =
      (weightedFourier u : 𝓢'(E, F)) := by
  have h := congrArg 𝓕 (besselPotential_toDistribution u)
  rwa [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
    Lp.fourier_toTemperedDistribution_eq] at h

/-- `weightedFourier u` is the unique `L²` function representing `⟨ξ⟩^s 𝓕u`. -/
theorem weightedFourier_eq_iff {u : BesselPotentialSpace E F s 2}
    {g : Lp F 2 (volume : Measure E)} :
    weightedFourier u = g ↔
      smulLeftCLM F (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ)) (𝓕 u.toDistribution) =
        (g : 𝓢'(E, F)) := by
  rw [smulLeftCLM_fourier_toDistribution]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ injective_lp_toTemperedDistribution h⟩

variable (E F s) in
/-- **Fourier description of `H^s`, `L²` form**: `u ↦ ⟨ξ⟩^s 𝓕u` is a linear isometric equivalence
`H^s(E; F) ≃ₗᵢ[ℂ] L²(E; F)`. -/
def weightedFourierₗᵢ : BesselPotentialSpace E F s 2 ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure E) :=
  (besselLpₗᵢ E F s 2).trans (Lp.fourierTransformₗᵢ E F)

/-- `weightedFourierₗᵢ E F s u` equals `weightedFourier u`. -/
@[simp]
theorem weightedFourierₗᵢ_apply (u : BesselPotentialSpace E F s 2) :
    weightedFourierₗᵢ E F s u = weightedFourier u :=
  rfl

/-- `‖u‖_{H^s} = ‖⟨ξ⟩^s 𝓕u‖_{L²}`. -/
theorem norm_weightedFourier (u : BesselPotentialSpace E F s 2) :
    ‖weightedFourier u‖ = ‖u‖ :=
  (weightedFourierₗᵢ E F s).norm_map u

/-- `⟪u, v⟫_{H^s} = ⟪⟨ξ⟩^s 𝓕u, ⟨ξ⟩^s 𝓕v⟫_{L²}`. -/
theorem inner_weightedFourier (u v : BesselPotentialSpace E F s 2) :
    inner ℂ (weightedFourier u) (weightedFourier v) = inner ℂ u v :=
  (weightedFourierₗᵢ E F s).inner_map_map u v

end L2Form

/-! ### The weighted form: `𝓕u ∈ L²((1 + ‖ξ‖²)^s dξ)` -/

section WeightedForm

/-- The Fourier transform `𝓕u` of `u ∈ H^s`, as an element of `L²((1 + ‖ξ‖²)^s dξ; F)`. -/
def fourierRep (u : BesselPotentialSpace E F s 2) : Lp F 2 (hsMeasure E s) :=
  weightMulₗᵢ E F s (weightedFourier u)

/-- `fourierRep u = ⟨ξ⟩^{-s} weightedFourier u` almost everywhere. -/
theorem coeFn_fourierRep (u : BesselPotentialSpace E F s 2) :
    (fourierRep u : E → F) =ᵐ[volume] fun ξ ↦ weightInv s ξ • weightedFourier u ξ :=
  (absolutelyContinuous_hsMeasure s).ae_le (coeFn_weightMulₗᵢ s _)

/-- `𝓕u = ⟨ξ⟩^{-s} (⟨ξ⟩^s 𝓕u)` as tempered distributions. -/
theorem fourier_toDistribution_eq_smulLeftCLM (u : BesselPotentialSpace E F s 2) :
    𝓕 u.toDistribution =
      smulLeftCLM F (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ))
        (weightedFourier u : 𝓢'(E, F)) := by
  rw [← smulLeftCLM_fourier_toDistribution, smulLeftCLM_smulLeftCLM_apply (by fun_prop)
    (by fun_prop)]
  convert! (smulLeftCLM_const 1 (𝓕 u.toDistribution)).symm using 1
  · simp
  · congr
    ext ξ
    rw [Pi.mul_apply]
    norm_cast
    rw [← Real.rpow_add (by positivity)]
    ring_nf
    simp

/-- **Fourier description of `H^s`, weighted form**: the Fourier transform of `u ∈ H^s` is the
function `fourierRep u ∈ L²((1 + ‖ξ‖²)^s dξ)`: `𝓕u(φ) = ∫ φ(ξ) • fourierRep u ξ dξ` for every
Schwartz function `φ`. -/
theorem fourier_apply_eq_integral (u : BesselPotentialSpace E F s 2) (φ : 𝓢(E, ℂ)) :
    𝓕 u.toDistribution φ = ∫ ξ, φ ξ • fourierRep u ξ := by
  rw [fourier_toDistribution_eq_smulLeftCLM, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierRep u] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_smul, smul_eq_mul, weightInv,
    mul_comm]

/-- `φ • 𝓕u` is integrable for `u ∈ H^{s'}` and Schwartz `φ`. -/
theorem integrable_smul_fourierRep {s' : ℝ} (u : BesselPotentialSpace E F s' 2) (φ : 𝓢(E, ℂ)) :
    Integrable (fun ξ ↦ φ ξ • fourierRep u ξ) := by
  have hc : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s' / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  set ψ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s' / 2) : ℝ) : ℂ)) φ
  have h1 : Integrable (fun ξ ↦ ψ ξ • weightedFourier u ξ) :=
    memLp_one_iff_integrable.1 ((ψ.memLp 2 two_ne_zero volume).smul (Lp.memLp (weightedFourier u)))
  refine h1.congr ?_
  filter_upwards [coeFn_fourierRep u] with ξ hξ
  rw [hξ, smul_smul, SchwartzMap.smulLeftCLM_apply_apply hc, smul_eq_mul, weightInv, mul_comm]

variable (E F s) in
/-- **Fourier description of `H^s`, weighted form**: `u ↦ 𝓕u` is a linear isometric equivalence
`H^s(E; F) ≃ₗᵢ[ℂ] L²((1 + ‖ξ‖²)^s dξ; F)`; in particular
`‖u‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕u(ξ)‖² dξ`. -/
def fourierRepₗᵢ : BesselPotentialSpace E F s 2 ≃ₗᵢ[ℂ] Lp F 2 (hsMeasure E s) :=
  (weightedFourierₗᵢ E F s).trans (weightMulₗᵢ E F s)

/-- `fourierRepₗᵢ E F s u` equals `fourierRep u`. -/
@[simp]
theorem fourierRepₗᵢ_apply (u : BesselPotentialSpace E F s 2) :
    fourierRepₗᵢ E F s u = fourierRep u :=
  rfl

/-- `‖u‖_{H^s} = ‖𝓕u‖_{L²((1 + ‖ξ‖²)^s dξ)}`. -/
theorem norm_fourierRep (u : BesselPotentialSpace E F s 2) : ‖fourierRep u‖ = ‖u‖ :=
  (fourierRepₗᵢ E F s).norm_map u

/-- `‖u‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕u(ξ)‖² dξ` (as extended reals). -/
theorem enorm_sq_eq_lintegral (u : BesselPotentialSpace E F s 2) :
    ‖u‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖fourierRep u ξ‖ₑ ^ 2 := by
  rw [← lintegral_hsMeasure, lintegral_enorm_sq_eq_enorm_sq, ← (fourierRepₗᵢ E F s).eNorm_map u,
    fourierRepₗᵢ_apply]

/-- `⟪u, v⟫_{H^s} = ⟪𝓕u, 𝓕v⟫_{L²((1 + ‖ξ‖²)^s dξ)}`. -/
theorem inner_fourierRep (u v : BesselPotentialSpace E F s 2) :
    inner ℂ (fourierRep u) (fourierRep v) = inner ℂ u v :=
  (fourierRepₗᵢ E F s).inner_map_map u v

/-- `(fourierRep u : E → F)` is almost everywhere strongly measurable with respect to `volume`. -/
theorem aestronglyMeasurable_fourierRep (u : BesselPotentialSpace E F s 2) :
    AEStronglyMeasurable (fourierRep u : E → F) volume :=
  (Lp.aestronglyMeasurable (fourierRep u)).mono_ac (absolutelyContinuous_hsMeasure s)

/-- The Fourier transform `fourierRep u` of `u ∈ H^s` is locally integrable. -/
theorem locallyIntegrable_fourierRep (u : BesselPotentialSpace E F s 2) :
    LocallyIntegrable (fourierRep u : E → F) volume := by
  have h1 : LocallyIntegrable (weightedFourier u : E → F) volume :=
    (Lp.memLp _).locallyIntegrable one_le_two
  have h2 := (locallyIntegrableOn_univ.2 h1).continuousOn_smul isClosed_univ.isLocallyClosed
    (continuous_weightInv s).continuousOn
  exact (locallyIntegrableOn_univ.1 h2).congr (coeFn_fourierRep u).symm

/-- `∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖fourierRep u ξ‖ₑ ^ 2` is finite. -/
theorem lintegral_fourierRep_lt_top (u : BesselPotentialSpace E F s 2) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖fourierRep u ξ‖ₑ ^ 2 < ⊤ := by
  rw [← enorm_sq_eq_lintegral]
  exact ENNReal.pow_lt_top eNorm_lt_top

/-- `‖u‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖G(ξ)‖² dξ` for any representative `G` of the Fourier transform
of `u`, e.g. the Fourier transform of the same distribution in another `H^{s'}`. -/
theorem enorm_sq_eq_lintegral_of_ae_eq (u : BesselPotentialSpace E F s 2) {G : E → F}
    (hG : (fourierRep u : E → F) =ᵐ[volume] G) :
    ‖u‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖G ξ‖ₑ ^ 2 := by
  rw [enorm_sq_eq_lintegral]
  refine lintegral_congr_ae ?_
  filter_upwards [hG] with ξ hξ
  rw [hξ]

/-- **Uniqueness of the Fourier representative.** If the Fourier transform of `u ∈ H^s` is
represented by a locally integrable function `h` (`𝓕u(φ) = ∫ φ(ξ) • h(ξ) dξ`), then
`fourierRep u = h` almost everywhere. -/
theorem fourierRep_ae_eq_of_fourier_apply_eq_integral (u : BesselPotentialSpace E F s 2)
    {h : E → F} (hh : LocallyIntegrable h volume)
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u.toDistribution φ = ∫ ξ, φ ξ • h ξ) :
    (fourierRep u : E → F) =ᵐ[volume] h :=
  ae_eq_of_fourier_apply_eq_integral u.locallyIntegrable_fourierRep hh
    u.fourier_apply_eq_integral H

/-- **The Fourier transform does not depend on the order**: if `u ∈ H^s` and `v ∈ H^{s'}` are
the same tempered distribution, then `fourierRep u = fourierRep v` almost everywhere. -/
theorem fourierRep_ae_eq {s' : ℝ} (u : BesselPotentialSpace E F s 2)
    (v : BesselPotentialSpace E F s' 2) (huv : u.toDistribution = v.toDistribution) :
    (fourierRep u : E → F) =ᵐ[volume] fourierRep v :=
  u.fourierRep_ae_eq_of_fourier_apply_eq_integral v.locallyIntegrable_fourierRep
    (huv ▸ v.fourier_apply_eq_integral)

end WeightedForm

/-! ### Fourier multipliers between Bessel potential spaces -/

section Multiplier

variable {t : ℝ}

/-- **Fourier multipliers, `L²` form**: if `𝓕v = g • 𝓕u` for `u ∈ H^s`, `v ∈ H^t` and `g` of
temperate growth, then `⟨ξ⟩^t 𝓕v = ⟨ξ⟩^{t-s} g • ⟨ξ⟩^s 𝓕u` a.e. -/
theorem weightedFourier_ae_eq_of_fourier_eq {u : BesselPotentialSpace E F s 2}
    {v : BesselPotentialSpace E F t 2} {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (h : 𝓕 v.toDistribution = smulLeftCLM F g (𝓕 u.toDistribution)) :
    weightedFourier v =ᵐ[volume] fun ξ ↦
      ((((1 + ‖ξ‖ ^ 2) ^ ((t - s) / 2) : ℝ) : ℂ) * g ξ) • weightedFourier u ξ := by
  refine ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq (by fun_prop) (Eq.symm ?_)
  rw [← smulLeftCLM_fourier_toDistribution, ← smulLeftCLM_fourier_toDistribution, h,
    smulLeftCLM_smulLeftCLM_apply hg (by fun_prop),
    smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop)]
  congr 2
  ext ξ
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity), mul_comm]
  congr 3
  ring

/-- **Fourier multipliers, weighted form**: if `𝓕v = g • 𝓕u` for `u ∈ H^s`, `v ∈ H^t` and `g` of
temperate growth, then `fourierRep v = g • fourierRep u` a.e. -/
theorem fourierRep_ae_eq_of_fourier_eq {u : BesselPotentialSpace E F s 2}
    {v : BesselPotentialSpace E F t 2} {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (h : 𝓕 v.toDistribution = smulLeftCLM F g (𝓕 u.toDistribution)) :
    (fourierRep v : E → F) =ᵐ[volume] fun ξ ↦ g ξ • fourierRep u ξ := by
  filter_upwards [coeFn_fourierRep v, coeFn_fourierRep u,
    weightedFourier_ae_eq_of_fourier_eq hg h] with ξ hv hu hw
  rw [hv, hu, hw, smul_smul, smul_smul]
  congr 1
  simp only [weightInv]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity), mul_comm]
  congr 3
  ring

end Multiplier

end BesselPotentialSpace

/-! ### The Fourier characterization of `H^s` -/

section FourierChar

/-- An element of `L²((1 + ‖ξ‖²)^t dξ)` representing the Fourier transform of a tempered
distribution `u` is the image of `u` under the Fourier isometry `fourierRepₗᵢ`. -/
theorem toDistribution_fourierRepₗᵢ_symm {t : ℝ} {u : 𝓢'(E, F)} {g : Lp F 2 (hsMeasure E t)}
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) :
    ((BesselPotentialSpace.fourierRepₗᵢ E F t).symm g).toDistribution = u := by
  set v := (BesselPotentialSpace.fourierRepₗᵢ E F t).symm g
  have hv : BesselPotentialSpace.fourierRep v = g :=
    (BesselPotentialSpace.fourierRepₗᵢ E F t).apply_symm_apply g
  have hF : 𝓕 v.toDistribution = 𝓕 u := by
    ext φ
    rw [BesselPotentialSpace.fourier_apply_eq_integral, hv, H]
  calc v.toDistribution = 𝓕⁻ (𝓕 v.toDistribution) := (fourierInv_fourier_eq _).symm
    _ = 𝓕⁻ (𝓕 u) := by rw [hF]
    _ = u := fourierInv_fourier_eq _

/-- **Membership in `H^t` from the Fourier side.** If the Fourier transform of a tempered
distribution `u` is a function `h ∈ L²((1 + ‖ξ‖²)^t dξ)`, then `u ∈ H^t`. -/
theorem memSobolev_of_fourier_apply_eq_integral {t : ℝ} {u : 𝓢'(E, F)} {h : E → F}
    (hh : MemLp h 2 (hsMeasure E t)) (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • h ξ) :
    MemSobolev t 2 u := by
  have H' : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • (hh.toLp h : E → F) ξ := fun φ ↦ by
    rw [H]
    refine integral_congr_ae ?_
    filter_upwards [(absolutelyContinuous_hsMeasure t).ae_le hh.coeFn_toLp] with ξ hξ
    rw [hξ]
  rw [← toDistribution_fourierRepₗᵢ_symm H']
  exact BesselPotentialSpace.memSobolev _

/-- **Fourier characterization of `H^t`**: a tempered distribution `u` lies in `H^t` iff its
Fourier transform is a locally integrable function `g` (`𝓕u(φ) = ∫ φ(ξ) • g(ξ) dξ`) with
`∫ (1 + ‖ξ‖²)^t ‖g(ξ)‖² dξ < ∞`. -/
theorem memSobolev_two_iff_lintegral {t : ℝ} {u : 𝓢'(E, F)} :
    MemSobolev t 2 u ↔ ∃ g : E → F, LocallyIntegrable g volume ∧
      (∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) ∧
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * ‖g ξ‖ₑ ^ 2 < ⊤ := by
  refine ⟨fun hu ↦ ?_, fun ⟨g, hgl, hg, hfin⟩ ↦ ?_⟩
  · set v := BesselPotentialSpace.ofMemSobolev hu
    exact ⟨BesselPotentialSpace.fourierRep v, v.locallyIntegrable_fourierRep,
      v.fourier_apply_eq_integral, v.lintegral_fourierRep_lt_top⟩
  · exact memSobolev_of_fourier_apply_eq_integral
      ((memLp_hsMeasure_iff hgl.aestronglyMeasurable).2 hfin) hg

end FourierChar

end PDEResLib

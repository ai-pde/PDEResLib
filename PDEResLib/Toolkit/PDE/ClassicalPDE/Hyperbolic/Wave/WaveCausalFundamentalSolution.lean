import Mathlib.Analysis.Distribution.Support
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PDEResLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz

/-!
# The causal fundamental solution of the wave operator via its spatial Fourier symbol

Let `E_d(t, ·) ∈ 𝓢'(ℝᵈ)` be the causal fundamental solution of `∂_t² − Δ_x` in `d` spatial
dimensions. Its *unitary* spatial Fourier transform is

  `Ê_d(t, ξ) = (2π)^{-d/2} H(t) sin(t|ξ|)/|ξ|`      (`Wave.CausalFS.symbol d t ξ`),

with `H` the Heaviside function. This module provides the infrastructure used to formalize
statements about `E_d` (USTC PDE2 Lecture-note Problem 5.2.9, `problem_1390`):

* `Wave.CausalFS.HasCausalSymbol E` — the hypothesis "the unitary spatial Fourier transform of
  `E d t` is the symbol", for a family `E : (d : ℕ) → ℝ → 𝓢'(ℝᵈ, ℂ)` and every `d ≥ 1`, encoded on
  the Fourier side as `⟨E_d(t), ℱψ⟩ = ∫ symbol · ψ` for all Schwartz `ψ` (the library's unitary
  transform `FourierSchwartz.unitaryS`, `ℱψ(ξ) = (2π)^{-d/2} ∫ e^{-i x·ξ} ψ(x) dx`);
* `Wave.CausalFS.causalFS d t` — the distribution with this symbol, constructed as the `L^∞`
  function `symbol d t` paired with the inverse unitary transform (`unitarySInvCLM`); hence the
  hypothesis is satisfiable (`exists_hasCausalSymbol`) and determines `E d t` uniquely
  (`HasCausalSymbol.eq_causalFS`); `E d t = 0` for `t ≤ 0` (`HasCausalSymbol.eq_zero_of_nonpos`);
* `Wave.CausalFS.spacetime E` — the space-time distribution `Φ ↦ ∫ ⟨E(t), Φ(t, ·)⟩ dt` on the test
  functions `𝓓(ℝ × V, ℂ)` (slices `Φ(t, ·)` are compactly supported smooth functions, hence
  Schwartz:
  `sliceSchwartz`); its support `Distribution.dsupport (spacetime E)` is Mathlib's distributional
  support. Causality: `dsupport_spacetime_subset_nonneg` (`supp ⊆ {t ≥ 0}` when `E t = 0` for
  `t ≤ 0`);
* the radial dimension shift: `extendZero d : ℝᵈ →ₗᵢ ℝ^{d+2}`, `x ↦ (x, 0, 0)`, and for a Schwartz
  function `φ` on `ℝ^{d+2}` the Schwartz function on `ℝᵈ`

    `dimShiftTest d φ (x) = (2π/d) |x|² φ(x, 0, 0)`.

  For a radial `φ(y) = φ₀(|y|)` this is `(2π/d) |x|² φ₀(|x|)`, and
  `∫_{ℝ^{d+2}} u(|y|) φ₀(|y|) dy = ω_{d+1} ∫₀^∞ u(r) r^{d+1} φ₀(r) dr
   = ∫_{ℝᵈ} u(|x|) (2π/d)|x|² φ₀(|x|) dx` (`ω_{d+1}/ω_{d−1} = 2π/d`): a radial distribution on
  `ℝ^{d+2}` and the radial distribution on `ℝᵈ` *with the same radial profile* `u` are related by
  `⟨u^{(d+2)}, φ⟩ = ⟨u^{(d)}, dimShiftTest d φ⟩`; this is proved for radial profiles given by
  functions, `integral_radial_mul_eq_integral_dimShiftTest`
  (`∫_{ℝ^{d+2}} u(|y|) φ(y) dy = ∫_{ℝᵈ} u(|x|) dimShiftTest d φ (x) dx` for every `u : ℝ → ℂ`), via
  polar coordinates `integral_fun_norm_euclidean` and `(d+2) vol(B^{d+2}) = 2π vol(B^d)`
  (`unitBall_volume_real_succ_succ`). The recurrence
  `E_{d+2}(t, r) = (1/(2πt)) ∂_t E_d(t, r)` "understood for radial distributions" is therefore the
  statement `⟨E_{d+2}(t), φ⟩ = (1/(2πt)) ∂_t ⟨E_d(t), dimShiftTest d φ⟩` for radial `φ`;
* the Fourier-side computation of the recurrence (step (9) of the source):
  `symbol_hasDerivAt_time` (`∂_t [(2π)^{-d/2} sin(tρ)/ρ] = (2π)^{-d/2} cos(tρ)`) and
  `symbol_hasDerivAt_dimension_shift`
  (`−(1/ρ) ∂_ρ [(2π)^{-d/2} cos(tρ)/(2πt)] = (2π)^{-(d+2)/2} sin(tρ)/ρ`).
-/

open Real MeasureTheory SchwartzMap FourierSchwartz FourierTransform Filter Topology
open scoped SchwartzMap Distributions ContDiff FourierTransform

noncomputable section

namespace Wave.CausalFS

/-! ### The causal Fourier symbol `(2π)^{-d/2} H(t) sin(t|ξ|)/|ξ|` -/

/-- The unitary spatial Fourier symbol of the causal fundamental solution,
`(2π)^{-d/2} H(t) sin(t|ξ|)/|ξ|` (`H(t) = 1` for `t > 0`, `0` otherwise; the value at `ξ = 0`,
where Lean's `sin 0 / 0 = 0`, is irrelevant for `d ≥ 1`). -/
def symbol (d : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * π) ^ (-(d : ℝ) / 2) * (if 0 < t then 1 else 0) * (Real.sin (t * ‖ξ‖) / ‖ξ‖)

/-- The causal symbol vanishes for `t ≤ 0`. -/
theorem symbol_of_nonpos {d : ℕ} {t : ℝ} (ht : t ≤ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    symbol d t ξ = 0 := by
  simp [symbol, not_lt.mpr ht]

section Bound

variable {V : Type*} [NormedAddCommGroup V]

/-- `|sin(t|ξ|)/|ξ|| ≤ |t|`. -/
theorem abs_sin_mul_norm_div_norm_le (t : ℝ) (ξ : V) : |Real.sin (t * ‖ξ‖) / ‖ξ‖| ≤ |t| := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    calc |Real.sin (t * ‖ξ‖)| ≤ |t * ‖ξ‖| := Real.abs_sin_le_abs
      _ = |t| * ‖ξ‖ := by rw [abs_mul, abs_of_pos hn]

end Bound

/-- The causal symbol is bounded by a multiple of `|t|`. -/
theorem abs_symbol_le (d : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    |symbol d t ξ| ≤ (2 * π) ^ (-(d : ℝ) / 2) * |t| := by
  unfold symbol
  have hc : (0 : ℝ) < (2 * π) ^ (-(d : ℝ) / 2) := by positivity
  rw [abs_mul, abs_mul, abs_of_pos hc]
  have h1 : |(if 0 < t then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  calc (2 * π) ^ (-(d : ℝ) / 2) * |if 0 < t then (1 : ℝ) else 0| * |Real.sin (t * ‖ξ‖) / ‖ξ‖|
      ≤ (2 * π) ^ (-(d : ℝ) / 2) * 1 * |t| :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hc.le) (abs_sin_mul_norm_div_norm_le t ξ)
          (abs_nonneg _) (by positivity)
    _ = (2 * π) ^ (-(d : ℝ) / 2) * |t| := by ring

/-- The causal symbol is measurable in the frequency. -/
theorem measurable_symbol (d : ℕ) (t : ℝ) : Measurable (symbol d t) := by
  unfold symbol
  exact measurable_const.mul
    ((Real.measurable_sin.comp (measurable_const.mul measurable_norm)).div measurable_norm)

/-- The symbol is an `L^∞` function of `ξ`. -/
theorem memLp_top_symbol (d : ℕ) (t : ℝ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (symbol d t ξ : ℂ)) ⊤ volume :=
  memLp_top_of_bound (Complex.measurable_ofReal.comp (measurable_symbol d t)).aestronglyMeasurable
    ((2 * π) ^ (-(d : ℝ) / 2) * |t|)
    (ae_of_all _ fun ξ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_symbol_le d t ξ)

/-- The symbol as an element of `L^∞(ℝᵈ)`. -/
def symbolLp (d : ℕ) (t : ℝ) : Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_top_symbol d t).toLp _

/-! ### The inverse unitary Fourier transform on Schwartz space -/

section UnitaryInverse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The inverse unitary Fourier transform `ψ ↦ (2π)^{-d/2} ∫ e^{i⟪ξ,x⟫} ψ(ξ) dξ` as a continuous
linear map of Schwartz space (`(2π)^{-d/2} • (𝓕⁻ ψ) ∘ ((2π)⁻¹ • ·)`). -/
def unitarySInvCLM : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  (unitaryConst V : ℂ) •
    ((compCLMOfContinuousLinearEquiv ℂ (scaleEquiv (2 * π)⁻¹ two_pi_inv_ne_zero)) ∘L
      (FourierTransform.fourierCLE ℂ 𝓢(V, ℂ)).symm)

/-- The bundled inverse unitary Fourier transform has the values of `unitaryFTInv`. -/
theorem unitarySInvCLM_apply (ψ : 𝓢(V, ℂ)) (x : V) :
    unitarySInvCLM ψ x = unitaryFTInv (ψ : V → ℂ) x := by
  have h : unitarySInvCLM ψ = (unitaryConst V : ℂ) •
      compCLMOfContinuousLinearEquiv ℂ (scaleEquiv (2 * π)⁻¹ two_pi_inv_ne_zero) (𝓕⁻ ψ) := rfl
  rw [h, smul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, scaleEquiv_apply,
    fourierInv_coe, unitaryFTInv_eq, Complex.coe_smul]

/-- The bundled inverse unitary Fourier transform as a function. -/
theorem unitarySInvCLM_coe (ψ : 𝓢(V, ℂ)) : ⇑(unitarySInvCLM ψ) = unitaryFTInv (ψ : V → ℂ) :=
  funext (unitarySInvCLM_apply ψ)

/-- `ℱ⁻¹ (ℱ ψ) = ψ` on Schwartz space. -/
theorem unitarySInvCLM_unitaryS (ψ : 𝓢(V, ℂ)) : unitarySInvCLM (unitaryS ψ) = ψ := by
  ext x
  rw [unitarySInvCLM_apply, unitaryS_coe, unitaryFTInv_unitaryFT]

/-- **Fourier inversion** in the unitary convention, the other order: `ℱ (ℱ⁻¹ ψ) = ψ`. -/
theorem unitaryFT_unitaryFTInv (ψ : 𝓢(V, ℂ)) (ξ : V) :
    unitaryFT (unitaryFTInv (ψ : V → ℂ)) ξ = ψ ξ := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hfun : unitaryFTInv (ψ : V → ℂ) =
      fun x ↦ (unitaryConst V : ℂ) • (𝓕⁻ (ψ : V → ℂ)) ((2 * π)⁻¹ • x) := by
    funext x
    rw [unitaryFTInv_eq, Complex.coe_smul]
  rw [unitaryFT_eq, hfun]
  have hlin : 𝓕 (fun x : V ↦ ((unitaryConst V : ℂ) • (𝓕⁻ (ψ : V → ℂ)) ((2 * π)⁻¹ • x) : ℂ))
        ((2 * π)⁻¹ • ξ)
      = (unitaryConst V : ℂ) •
        𝓕 (fun x : V ↦ ((𝓕⁻ (ψ : V → ℂ)) ((2 * π)⁻¹ • x) : ℂ)) ((2 * π)⁻¹ • ξ) := by
    simp only [Real.fourier_eq]
    rw [← integral_smul]
    refine congrArg (fun g : V → ℂ ↦ ∫ x, g x) ?_
    funext x
    rw [smul_comm]
  rw [hlin, fourier_comp_smul_apply _ (inv_ne_zero h2π.ne'), inv_inv, smul_inv_smul₀ h2π.ne',
    ← fourierInv_coe, ← fourier_coe, FourierTransform.fourier_fourierInv_eq, inv_pow, inv_inv,
    abs_of_pos (pow_pos h2π _), Complex.coe_smul, smul_smul, smul_smul, ← sq,
    unitaryConst_sq_mul_two_pi_pow, one_smul]

/-- `ℱ (ℱ⁻¹ ψ) = ψ` on Schwartz space. -/
theorem unitaryS_unitarySInvCLM (ψ : 𝓢(V, ℂ)) : unitaryS (unitarySInvCLM ψ) = ψ := by
  ext ξ
  rw [unitaryS_apply, unitarySInvCLM_coe, unitaryFT_unitaryFTInv]

end UnitaryInverse

/-! ### The causal fundamental solution with the given symbol -/

/-- The tempered distribution on `ℝᵈ` whose unitary Fourier transform is `symbol d t`:
`⟨causalFS d t, ψ⟩ = ∫ symbol d t (ξ) · (ℱ⁻¹ψ)(ξ) dξ`. -/
def causalFS (d : ℕ) (t : ℝ) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ _
    ((Lp.toTemperedDistribution (symbolLp d t) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ) ∘L
      unitarySInvCLM)

/-- The causal fundamental solution at time `t`, tested against `ψ`. -/
theorem causalFS_apply (d : ℕ) (t : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    causalFS d t ψ = ∫ ξ, (symbol d t ξ : ℂ) * unitarySInvCLM ψ ξ := by
  change Lp.toTemperedDistribution (symbolLp d t) (unitarySInvCLM ψ) = _
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_top_symbol d t).coeFn_toLp] with ξ hξ
  have hξ' : (symbolLp d t : EuclideanSpace ℝ (Fin d) → ℂ) ξ = (symbol d t ξ : ℂ) := hξ
  rw [hξ', smul_eq_mul, mul_comm]

/-- The defining property: `⟨causalFS d t, ℱψ⟩ = ∫ symbol d t · ψ`. -/
theorem causalFS_apply_unitaryS (d : ℕ) (t : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    causalFS d t (unitaryS ψ) = ∫ ξ, (symbol d t ξ : ℂ) * ψ ξ := by
  rw [causalFS_apply, unitarySInvCLM_unitaryS]

/-- **Hypothesis of Problem 5.2.9**: the family `E : (d : ℕ) → ℝ → 𝓢'(ℝᵈ, ℂ)` has, for every
`d ≥ 1` and `t`, the unitary spatial Fourier transform `(2π)^{-d/2} H(t) sin(t|ξ|)/|ξ|`, i.e.
`⟨E_d(t), ℱψ⟩ = ∫ (2π)^{-d/2} H(t) (sin(t|ξ|)/|ξ|) ψ(ξ) dξ` for all Schwartz `ψ`. -/
def HasCausalSymbol (E : (d : ℕ) → ℝ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (t : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
    E d t (unitaryS ψ) =
      ∫ ξ, (((2 * π) ^ (-(d : ℝ) / 2) * (if 0 < t then 1 else 0) *
        (Real.sin (t * ‖ξ‖) / ‖ξ‖) : ℝ) : ℂ) * ψ ξ

/-- The causal fundamental solution has the causal symbol. -/
theorem hasCausalSymbol_causalFS : HasCausalSymbol (fun d t ↦ causalFS d t) :=
  fun d _ t ψ ↦ causalFS_apply_unitaryS d t ψ

/-- The hypothesis is satisfiable: the causal fundamental solution exists. -/
theorem exists_hasCausalSymbol : ∃ E : (d : ℕ) → ℝ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
    HasCausalSymbol E :=
  ⟨_, hasCausalSymbol_causalFS⟩

namespace HasCausalSymbol

variable {E : (d : ℕ) → ℝ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hE : HasCausalSymbol E)
include hE

/-- `⟨E_d(t), ψ⟩ = ∫ symbol · ℱ⁻¹ψ`. -/
theorem apply_eq {d : ℕ} (hd : 1 ≤ d) (t : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    E d t ψ = ∫ ξ, (symbol d t ξ : ℂ) * unitarySInvCLM ψ ξ := by
  have h := hE d hd t (unitarySInvCLM ψ)
  rwa [unitaryS_unitarySInvCLM] at h

/-- The hypothesis determines `E_d(t)`: it is `causalFS d t`. -/
theorem eq_causalFS {d : ℕ} (hd : 1 ≤ d) (t : ℝ) : E d t = causalFS d t := by
  ext ψ
  rw [hE.apply_eq hd, causalFS_apply]

/-- Causality: `E_d(t) = 0` for `t ≤ 0`. -/
theorem eq_zero_of_nonpos {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ≤ 0) : E d t = 0 := by
  ext ψ
  rw [hE.apply_eq hd]
  simp [symbol_of_nonpos ht]

end HasCausalSymbol

/-- Uniqueness: two families with the causal symbol agree in every dimension `d ≥ 1`. -/
theorem HasCausalSymbol.unique {E E' : (d : ℕ) → ℝ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hE : HasCausalSymbol E) (hE' : HasCausalSymbol E') {d : ℕ} (hd : 1 ≤ d) : E d = E' d := by
  funext t
  rw [hE.eq_causalFS hd, hE'.eq_causalFS hd]

/-! ### The space-time distribution and its support -/

section Spacetime

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The time slice `x ↦ Φ(t, x)` of a test function on `ℝ × V` is smooth. -/
theorem contDiff_slice (Φ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ × V)), ℂ)) (t : ℝ) :
    ContDiff ℝ ∞ fun x : V ↦ Φ (t, x) :=
  Φ.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The time slice of a test function has compact support. -/
theorem hasCompactSupport_slice (Φ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ × V)), ℂ)) (t : ℝ) :
    HasCompactSupport fun x : V ↦ Φ (t, x) := by
  refine HasCompactSupport.intro (Φ.hasCompactSupport.image continuous_snd) fun x hx ↦ ?_
  by_contra h
  exact hx ⟨(t, x), subset_tsupport _ h, rfl⟩

/-- The time slice `Φ(t, ·)` of a test function on `ℝ × V`, as a Schwartz function on `V`. -/
def sliceSchwartz (Φ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ × V)), ℂ)) (t : ℝ) : 𝓢(V, ℂ) :=
  (hasCompactSupport_slice Φ t).toSchwartzMap (contDiff_slice Φ t)

/-- The time slice of a test function has the values `Φ (t, x)`. -/
@[simp] theorem sliceSchwartz_apply (Φ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ × V)), ℂ)) (t : ℝ)
    (x : V) : sliceSchwartz Φ t x = Φ (t, x) := rfl

/-- The space-time distribution of a family `E : ℝ → 𝓢'(V, ℂ)` of spatial distributions:
`⟨E, Φ⟩ = ∫ ⟨E(t), Φ(t, ·)⟩ dt` on test functions `Φ ∈ 𝓓(ℝ × V, ℂ)`. Its distributional support
is `Distribution.dsupport (spacetime E) ⊆ ℝ × V`. -/
def spacetime (E : ℝ → 𝓢'(V, ℂ)) (Φ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ × V)), ℂ)) : ℂ :=
  ∫ t, E t (sliceSchwartz Φ t)

/-- If the slice `Φ(t, ·)` vanishes identically then it is the zero Schwartz function. -/
theorem sliceSchwartz_eq_zero {Φ : 𝓓((⊤ : TopologicalSpace.Opens (ℝ × V)), ℂ)} {t : ℝ}
    (h : ∀ x, Φ (t, x) = 0) : sliceSchwartz Φ t = 0 := by
  ext x
  simp [h x]

/-- A family vanishing for `t ≤ 0` has space-time distribution vanishing on `{t < 0}`. -/
theorem isVanishingOn_spacetime_neg {E : ℝ → 𝓢'(V, ℂ)} (hE : ∀ t, t ≤ 0 → E t = 0) :
    Distribution.IsVanishingOn (spacetime E) {p : ℝ × V | p.1 < 0} := by
  intro Φ hΦ
  unfold spacetime
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  change E t (sliceSchwartz Φ t) = 0
  rcases le_or_gt t 0 with ht | ht
  · rw [hE t ht]; rfl
  · rw [sliceSchwartz_eq_zero (fun x ↦ ?_), map_zero]
    by_contra h
    have hmem : (t, x) ∈ tsupport Φ := subset_tsupport _ h
    exact absurd (hΦ hmem) (not_lt.mpr ht.le)

/-- **Causality of the support**: if `E(t) = 0` for `t ≤ 0`, then
`supp (spacetime E) ⊆ {(t, x) : t ≥ 0}`. -/
theorem dsupport_spacetime_subset_nonneg {E : ℝ → 𝓢'(V, ℂ)} (hE : ∀ t, t ≤ 0 → E t = 0) :
    Distribution.dsupport (spacetime E) ⊆ {p : ℝ × V | 0 ≤ p.1} := by
  have hdisj := (isVanishingOn_spacetime_neg hE).disjoint_dsupport
    (isOpen_lt continuous_fst continuous_const)
  intro p hp
  by_contra h
  have hp' : p ∈ {p : ℝ × V | p.1 < 0} := by
    simp only [Set.mem_ofPred_eq]
    exact not_le.mp h
  exact Set.disjoint_left.mp hdisj hp' hp

end Spacetime

/-- The support of the causal fundamental solution lies in `{t ≥ 0}`. -/
theorem HasCausalSymbol.dsupport_spacetime_subset_nonneg
    {E : (d : ℕ) → ℝ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hE : HasCausalSymbol E) {d : ℕ}
    (hd : 1 ≤ d) :
    Distribution.dsupport (spacetime (E d)) ⊆ {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 ≤ p.1} :=
  CausalFS.dsupport_spacetime_subset_nonneg fun _ ht ↦ hE.eq_zero_of_nonpos hd ht

/-! ### Radial test functions and the dimension shift `ℝᵈ → ℝ^{d+2}` -/

/-- A function is radial if it depends only on the norm of its argument. -/
def IsRadial {W : Type*} [NormedAddCommGroup W] (φ : W → ℂ) : Prop :=
  ∀ y y' : W, ‖y‖ = ‖y'‖ → φ y = φ y'

/-- The coordinate embedding `ℝᵈ → ℝ^{d+2}`, `x ↦ (x₁, …, x_d, 0, 0)`, a linear isometry. -/
def extendZero (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) where
  toFun x := WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (0 : Fin 2 → ℝ))
  map_add' x y := by
    ext j
    simp only [WithLp.ofLp_add, PiLp.add_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_smul' c x := by
    ext j
    simp only [WithLp.ofLp_smul, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

/-- The extension by zero keeps the first `d` coordinates. -/
@[simp] theorem extendZero_apply_castAdd (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    extendZero d x (Fin.castAdd 2 i) = x i := by
  simp [extendZero, Fin.append_left]

/-- The last two coordinates of the extension by zero vanish. -/
@[simp] theorem extendZero_apply_natAdd (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin 2) :
    extendZero d x (Fin.natAdd d i) = 0 := by
  simp [extendZero, Fin.append_right]

/-- The extension by zero preserves the norm. -/
theorem norm_extendZero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ‖extendZero d x‖ = ‖x‖ :=
  (extendZero d).norm_map x

/-- The squared norm has temperate growth. -/
theorem hasTemperateGrowth_ofReal_norm_sq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] :
    (fun x : W ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
  Function.HasTemperateGrowth.comp Complex.hasTemperateGrowth_ofReal
    (Function.hasTemperateGrowth_norm_sq W)

/-- The **dimension-shift test function**: for `φ ∈ 𝓢(ℝ^{d+2})`,
`dimShiftTest d φ (x) = (2π/d) |x|² φ(x, 0, 0) ∈ 𝓢(ℝᵈ)`. For radial `φ = φ₀(|·|)` the pairing of a
radial distribution on `ℝ^{d+2}` with `φ` equals the pairing of the radial distribution on `ℝᵈ` with
the same profile against `dimShiftTest d φ` (polar coordinates, `ω_{d+1}/ω_{d−1} = 2π/d`). -/
def dimShiftTest (d : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((2 * π / d : ℝ) : ℂ) •
    smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ ((‖x‖ ^ 2 : ℝ) : ℂ))
      (compCLMOfAntilipschitz ℂ (extendZero d).toContinuousLinearMap.hasTemperateGrowth
        (extendZero d).antilipschitzWith φ)

/-- Formula for the test function used in the dimension shift. -/
theorem dimShiftTest_apply (d : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    dimShiftTest d φ x = ((2 * π / d : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) * φ (extendZero d x) := by
  have h1 : dimShiftTest d φ x = ((2 * π / d : ℝ) : ℂ) •
      (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ ((‖x‖ ^ 2 : ℝ) : ℂ))
        (compCLMOfAntilipschitz ℂ (extendZero d).toContinuousLinearMap.hasTemperateGrowth
          (extendZero d).antilipschitzWith φ)) x := rfl
  rw [h1, smulLeftCLM_apply_apply hasTemperateGrowth_ofReal_norm_sq]
  change _ • (_ • φ (extendZero d x)) = _
  rw [smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The dimension-shift test function vanishes at the origin. -/
theorem dimShiftTest_zero (d : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) :
    dimShiftTest d φ 0 = 0 := by
  simp [dimShiftTest_apply]

/-! ### The polar-coordinate bridge for the dimension shift

For a radial function `u(|·|)` (any `u : ℝ → ℂ`) and a radial Schwartz function `φ` on `ℝ^{d+2}`,
`∫_{ℝ^{d+2}} u(|y|) φ(y) dy = ∫_{ℝᵈ} u(|x|) (dimShiftTest d φ)(x) dx`: a radial distribution on
`ℝ^{d+2}` given by the profile `u` and the radial distribution on `ℝᵈ` with the same profile are
related by the dimension shift. This justifies the encoding of the recurrence
`E_{d+2}(t, r) = (1/(2πt)) ∂_t E_d(t, r)` "for radial distributions" through `dimShiftTest`. -/

/-- `(d + 2) · vol(B^{d+2}) = 2π · vol(B^d)` for the unit balls (`ω_{d+1} = (2π/d) ω_{d−1}`),
`d ≥ 1`. -/
theorem unitBall_volume_real_succ_succ {d : ℕ} (hd : 1 ≤ d) :
    ((d + 2 : ℕ) : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).real (Metric.ball 0 1)
      = 2 * π * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
  have hball : ∀ m : ℕ, 1 ≤ m →
      (volume : Measure (EuclideanSpace ℝ (Fin m))).real (Metric.ball 0 1)
        = √π ^ m / Real.Gamma ((m : ℝ) / 2 + 1) := by
    intro m hm
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal]
    positivity
  rw [hball d hd, hball (d + 2) (by omega)]
  have hΓ : Real.Gamma (((d + 2 : ℕ) : ℝ) / 2 + 1)
      = ((d : ℝ) / 2 + 1) * Real.Gamma ((d : ℝ) / 2 + 1) := by
    have h : ((d + 2 : ℕ) : ℝ) / 2 + 1 = ((d : ℝ) / 2 + 1) + 1 := by
      simp only [Nat.cast_add, Nat.cast_ofNat]; ring
    rw [h, Real.Gamma_add_one (by positivity)]
  have hΓpos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [hΓ]
  have hsq : √π ^ (d + 2) = √π ^ d * π := by
    rw [pow_add, Real.sq_sqrt pi_pos.le]
  rw [hsq]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  field_simp

/-- The polar-coordinate identity `∫_{ℝᵐ} f(|x|) dx = m · vol(B^m) ∫₀^∞ r^{m−1} f(r) dr` on
`EuclideanSpace ℝ (Fin m)`, `m ≥ 1`. -/
theorem integral_fun_norm_euclidean {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin m), f ‖x‖ =
      ((m : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin m))).real (Metric.ball 0 1)) •
        ∫ r in Set.Ioi (0 : ℝ), r ^ (m - 1) • f r := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := inferInstance
  rw [MeasureTheory.integral_fun_norm_addHaar, finrank_euclideanSpace_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- **Polar-coordinate bridge for the dimension shift**: for every `u : ℝ → ℂ` and every radial
Schwartz function `φ` on `ℝ^{d+2}` (`d ≥ 1`),
`∫_{ℝ^{d+2}} u(|y|) φ(y) dy = ∫_{ℝᵈ} u(|x|) (dimShiftTest d φ)(x) dx`. -/
theorem integral_radial_mul_eq_integral_dimShiftTest {d : ℕ} (hd : 1 ≤ d) (u : ℝ → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ)) (hφ : IsRadial φ) :
    ∫ y : EuclideanSpace ℝ (Fin (d + 2)), u ‖y‖ * φ y =
      ∫ x : EuclideanSpace ℝ (Fin d), u ‖x‖ * dimShiftTest d φ x := by
  -- the radial profile of `φ`
  set e : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single (0 : Fin (d + 2)) (1 : ℝ) with he
  have hnorm_e : ‖e‖ = 1 := by rw [he]; simp
  set φ₀ : ℝ → ℂ := fun r ↦ φ (r • e) with hφ₀
  have hprof : ∀ y : EuclideanSpace ℝ (Fin (d + 2)), φ y = φ₀ ‖y‖ := by
    intro y
    apply hφ
    rw [norm_smul, hnorm_e, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
  set c : ℝ := 2 * π / d with hc
  -- the `ℝᵈ`-side integrand is `(2π/d) r^{d+1} u r φ₀ r`
  have h3 : (fun r : ℝ ↦ r ^ (d - 1) • (u r * ((c : ℂ) * ((r ^ 2 : ℝ) : ℂ) * φ₀ r)))
      = fun r : ℝ ↦ c • (r ^ (d + 2 - 1) • (u r * φ₀ r)) := by
    funext r
    simp only [Complex.real_smul, Complex.ofReal_pow]
    have hpow : (r : ℂ) ^ (d - 1) * (r : ℂ) ^ 2 = (r : ℂ) ^ (d + 2 - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc (r : ℂ) ^ (d - 1) * (u r * ((c : ℂ) * (r : ℂ) ^ 2 * φ₀ r))
        = (c : ℂ) * (((r : ℂ) ^ (d - 1) * (r : ℂ) ^ 2) * (u r * φ₀ r)) := by ring
      _ = _ := by rw [hpow]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hvol := unitBall_volume_real_succ_succ hd
  calc ∫ y : EuclideanSpace ℝ (Fin (d + 2)), u ‖y‖ * φ y
      = ∫ y : EuclideanSpace ℝ (Fin (d + 2)), (fun r ↦ u r * φ₀ r) ‖y‖ := by
        congr 1
        funext y
        simp only [hprof y]
    _ = (((d + 2 : ℕ) : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).real (Metric.ball 0 1)) •
          ∫ r in Set.Ioi (0 : ℝ), r ^ (d + 2 - 1) • (u r * φ₀ r) :=
        integral_fun_norm_euclidean (m := d + 2) (by omega) (fun r ↦ u r * φ₀ r)
    _ = ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) •
          ∫ r in Set.Ioi (0 : ℝ),
            r ^ (d - 1) • (u r * ((c : ℂ) * ((r ^ 2 : ℝ) : ℂ) * φ₀ r)) := by
        rw [h3, integral_smul, smul_smul]
        congr 1
        rw [hvol, hc]
        field_simp
    _ = ∫ x : EuclideanSpace ℝ (Fin d),
          (fun r : ℝ ↦ u r * ((c : ℂ) * ((r ^ 2 : ℝ) : ℂ) * φ₀ r)) ‖x‖ :=
        (integral_fun_norm_euclidean hd
          (fun r : ℝ ↦ u r * ((c : ℂ) * ((r ^ 2 : ℝ) : ℂ) * φ₀ r))).symm
    _ = ∫ x : EuclideanSpace ℝ (Fin d), u ‖x‖ * dimShiftTest d φ x := by
        congr 1
        funext x
        change u ‖x‖ * ((c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) * φ₀ ‖x‖) = _
        rw [dimShiftTest_apply, hprof (extendZero d x), norm_extendZero, hc]

/-! ### The Fourier-side recurrence (step (9) of the source) -/

/-- `∂_t [(2π)^{-d/2} sin(tρ)/ρ] = (2π)^{-d/2} cos(tρ)` for `ρ ≠ 0`: the time derivative of the
symbol produces no delta term since `sin(tρ)/ρ` vanishes at `t = 0`. -/
theorem symbol_hasDerivAt_time (d : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 * π) ^ (-(d : ℝ) / 2) * (Real.sin (s * ρ) / ρ))
      ((2 * π) ^ (-(d : ℝ) / 2) * Real.cos (t * ρ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * ρ) ρ t := by
    simpa using (hasDerivAt_id t).mul_const ρ
  have h2 := (h1.sin).div_const ρ
  rw [mul_div_cancel_right₀ _ hρ] at h2
  exact h2.const_mul ((2 * π) ^ (-(d : ℝ) / 2))

/-- `−(1/ρ) ∂_ρ [(2π)^{-d/2} cos(tρ)/(2πt)] = (2π)^{-(d+2)/2} sin(tρ)/ρ` for `t ≠ 0`, `ρ ≠ 0`:
the dimension-raising identity (7) applied to the time derivative of the symbol in dimension `d`
returns the symbol in dimension `d + 2`. -/
theorem symbol_hasDerivAt_dimension_shift (d : ℕ) {t : ℝ} (ht : t ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ (2 * π) ^ (-(d : ℝ) / 2) * Real.cos (t * r) / (2 * π * t))
      (-(ρ * ((2 * π) ^ (-((d + 2 : ℕ) : ℝ) / 2) * (Real.sin (t * ρ) / ρ)))) ρ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ t * r) t ρ := by
    simpa using (hasDerivAt_id ρ).const_mul t
  have h2 := ((h1.cos).const_mul ((2 * π) ^ (-(d : ℝ) / 2))).div_const (2 * π * t)
  refine h2.congr_deriv ?_
  have hpow : (2 * π) ^ (-((d + 2 : ℕ) : ℝ) / 2) = (2 * π) ^ (-(d : ℝ) / 2) / (2 * π) := by
    rw [eq_div_iff (by positivity)]
    rw [← Real.rpow_add_one (by positivity)]
    congr 1
    push_cast
    ring
  rw [hpow]
  have hπ : (2 * π) ≠ 0 := by positivity
  field_simp

end Wave.CausalFS

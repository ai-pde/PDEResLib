import PDEResearchLib.KineticTheory.AveragingLemma.DerivativeSource
import PDEResearchLib.KineticTheory.AveragingLemma.Periodic

/-!
# Stationary periodic kinetic regularity with a velocity-divergence source

Bouchut's Theorem 1.3 (J. Math. Pures Appl. 81 (2002)) with `p = 2`, `r = 0`, `m = 1` and
`β = s ≥ 0`, in the stationary periodic setting of `Periodic.lean`: phase space is
`L²_x(L²_v)` over the torus `𝕋ᵈ = (ℝ/ℤ)ᵈ`, and the equation
`v · ∇ₓ f = g₀ + ∑ⱼ ∂_{vⱼ} gⱼ` is tested against each spatial Fourier mode and Schwartz functions
in velocity. The spatial gain is `s / (2 + s)`.

On the torus every nonzero frequency has `|k| ≥ 1`, which plays the role of Bouchut's cutoff
`κ`; the zero mode carries no spatial weight. Hence no `‖f‖` term appears in the bound.

## Main results

* `IsWeakPeriodicStationaryDivSourceTransport`: the weak equation with source `g₀ + div_v g`.
* `periodicSpatialEnergy_le_of_weakStationaryDivSourceTransport_scale`: the bound at every
  scale `b > 0`; `periodicSpatialEnergy_le_of_weakStationaryDivSourceTransport_add` is `b = 1`.
* `periodicSpatialEnergy_le_of_weakStationaryDivSourceTransport`: the interpolated bound
  `‖|k|^{s/(2+s)} f‖² ≤ C (V^{1/(1+s)} ‖g₀‖^{2s/(1+s)} + V^{2/(2+s)} (∑ⱼ‖gⱼ‖²)^{s/(2+s)})`,
  `V = ‖|η|^s 𝓕ᵥ f‖²`, the squared form of Bouchut's (2.21) with `κ = 1` and no `‖f‖` term.
-/

open MeasureTheory UnitAddTorus FourierTransform
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.AveragingLemma

variable {d : ℕ}

/-- The ambient measure structure on `UnitAddCircle`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The space of square-integrable functions `Lp ℂ 2 (volume : Measure (Vel d))`. -/
local notation "L²ᵥ" => Lp ℂ 2 (volume : Measure (Vel d))
/-- The space of square-integrable functions `Lp L²ᵥ 2 (volume : Measure (UnitAddTorus (Fin d)))`.
-/
local notation "L²ₓᵥ" => Lp L²ᵥ 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- A nonzero lattice frequency has length at least one. -/
theorem one_le_nnnorm_torusWaveVector {k : Fin d → ℤ} (hk : k ≠ 0) :
    1 ≤ ‖torusWaveVector k‖₊ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h2 : |(k i : ℝ)| ≤ ‖torusWaveVector k‖ := by
    simpa [torusWaveVector, Real.norm_eq_abs] using
      PiLp.norm_apply_le (torusWaveVector k) i
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm]
  exact h1.trans h2

/-- The stationary transport equation `v · ∇ₓ f = g₀ + ∑ⱼ ∂_{vⱼ} gⱼ` on `𝕋ᵈ × ℝᵈ`, tested
against each spatial Fourier mode and Schwartz velocity tests. With `g = 0` it is
`IsWeakPeriodicStationaryTransport f g₀`. -/
def IsWeakPeriodicStationaryDivSourceTransport (f g₀ : L²ₓᵥ) (g : Fin d → L²ₓᵥ) : Prop :=
  ∀ k, IsStationaryDivSourceTransportMode (torusWaveVector k)
    (torusVelocityMode f k) (torusVelocityMode g₀ k) fun j => torusVelocityMode (g j) k

/-- An `L²` source is the case `g = 0` of a divergence source. -/
theorem IsWeakPeriodicStationaryTransport.isWeakPeriodicStationaryDivSourceTransport
    {f g₀ : L²ₓᵥ} (h : IsWeakPeriodicStationaryTransport f g₀) :
    IsWeakPeriodicStationaryDivSourceTransport f g₀ 0 := by
  intro k
  have h0 : torusVelocityMode (0 : L²ₓᵥ) k = 0 := by
    have h := tsum_enorm_sq_torusVelocityMode (0 : L²ₓᵥ)
    rw [enorm_zero, zero_pow two_ne_zero, ENNReal.tsum_eq_zero] at h
    simpa using h k
  have hz : (fun j => torusVelocityMode ((0 : Fin d → L²ₓᵥ) j) k) = 0 := funext fun _ => h0
  change IsStationaryDivSourceTransportMode _ _ _
    (fun j => torusVelocityMode ((0 : Fin d → L²ₓᵥ) j) k)
  rw [hz]
  exact (h k).isWeakDivSourceTransportMode

/-- The scale-`b` estimate at one lattice frequency, including the zero mode. -/
private theorem modeEnergy_le_of_weakStationaryDivSourceTransport
    {s : ℝ} (hs : 0 ≤ s) {f g₀ : L²ₓᵥ} {g : Fin d → L²ₓᵥ}
    (hfg : IsWeakPeriodicStationaryDivSourceTransport f g₀ g) {b : ℝ≥0} (hb : b ≠ 0)
    (k : Fin d → ℤ) :
    ‖torusWaveVector k‖ₑ ^ (2 * (s / (2 + s))) * ‖torusVelocityMode f k‖ₑ ^ 2 ≤
      9216 * (((b : ℝ≥0∞) ^ (2 * s))⁻¹ *
          velocityFrequencyEnergy s (𝓕 (torusVelocityMode f k) : L²ᵥ) +
        (b : ℝ≥0∞) ^ 2 * ‖torusVelocityMode g₀ k‖ₑ ^ 2 +
        (b : ℝ≥0∞) ^ 4 * ∑ j, ‖torusVelocityMode (g j) k‖ₑ ^ 2) := by
  by_cases hk : k = 0
  · subst hk
    have hw : torusWaveVector (0 : Fin d → ℤ) = 0 := by
      ext i
      simp [torusWaveVector]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · set F := torusVelocityMode f 0
      have hV : velocityFrequencyEnergy 0 (𝓕 F : L²ᵥ) = ‖F‖ₑ ^ 2 := by
        simp only [velocityFrequencyEnergy, mul_zero, ENNReal.rpow_zero, one_mul]
        rw [PDEResLib.lintegral_enorm_fourier_sq, PDEResLib.lintegral_enorm_sq_eq_enorm_sq]
      rw [hV, show (2 : ℝ) * (0 / (2 + 0)) = 0 by norm_num, show (2 : ℝ) * 0 = 0 by norm_num,
        ENNReal.rpow_zero, ENNReal.rpow_zero, inv_one, one_mul]
      calc ‖F‖ₑ ^ 2 ≤ 9216 * ‖F‖ₑ ^ 2 := le_mul_of_one_le_left' (by norm_num)
        _ ≤ _ := by
          gcongr
          rw [add_assoc]
          exact le_self_add
    · rw [hw, enorm_zero, ENNReal.zero_rpow_of_pos (by positivity), zero_mul]
      exact bot_le
  · exact (hfg k).spatialFrequencyEnergy_le hs (one_le_nnnorm_torusWaveVector hk) hb

/-- **Bouchut's Theorem 1.3, stationary periodic `L²` case, at a fixed scale**
(`p = 2`, `r = 0`, `m = 1`, `β = s ≥ 0`). For every `b > 0`,
`∑ₖ |k|^{2s/(2+s)} ‖f̂(k)‖² ≤ C (b^{-2s} V + b² ‖g₀‖² + b⁴ ∑ⱼ ‖gⱼ‖²)`, `V` the squared
homogeneous velocity seminorm of order `s`. The sources are unweighted `L²` functions, which is
weaker than (1.9): the weights there serve the time regularity, absent here. -/
theorem periodicSpatialEnergy_le_of_weakStationaryDivSourceTransport_scale
    {s : ℝ} (hs : 0 ≤ s) {f g₀ : L²ₓᵥ} {g : Fin d → L²ₓᵥ}
    (hfg : IsWeakPeriodicStationaryDivSourceTransport f g₀ g) {b : ℝ≥0} (hb : b ≠ 0) :
    periodicSpatialEnergy (s / (2 + s)) f ≤
      9216 * (((b : ℝ≥0∞) ^ (2 * s))⁻¹ * periodicVelocityEnergy s f +
        (b : ℝ≥0∞) ^ 2 * ‖g₀‖ₑ ^ 2 + (b : ℝ≥0∞) ^ 4 * ∑ j, ‖g j‖ₑ ^ 2) := by
  have hmode := ENNReal.tsum_le_tsum (modeEnergy_le_of_weakStationaryDivSourceTransport hs hfg hb)
  have hsum : ∑' k, ∑ j, ‖torusVelocityMode (g j) k‖ₑ ^ 2 = ∑ j, ‖g j‖ₑ ^ 2 := by
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact Finset.sum_congr rfl fun j _ => tsum_enorm_sq_torusVelocityMode (g j)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hsum, tsum_enorm_sq_torusVelocityMode] at hmode
  unfold periodicSpatialEnergy periodicVelocityEnergy
  exact hmode

/-- The scale `b = 1`: a linear bound of the spatial energy of order `s / (2 + s)` by the velocity
energy of order `s` and the squared source norms. -/
theorem periodicSpatialEnergy_le_of_weakStationaryDivSourceTransport_add
    {s : ℝ} (hs : 0 ≤ s) {f g₀ : L²ₓᵥ} {g : Fin d → L²ₓᵥ}
    (hfg : IsWeakPeriodicStationaryDivSourceTransport f g₀ g) :
    periodicSpatialEnergy (s / (2 + s)) f ≤
      9216 * (periodicVelocityEnergy s f + ‖g₀‖ₑ ^ 2 + ∑ j, ‖g j‖ₑ ^ 2) := by
  simpa only [ENNReal.coe_one, ENNReal.one_rpow, inv_one, one_pow, one_mul] using
    periodicSpatialEnergy_le_of_weakStationaryDivSourceTransport_scale hs hfg one_ne_zero

/-- **Bouchut's Theorem 1.3, stationary periodic `L²` case** (`p = 2`, `r = 0`, `m = 1`,
`β = s ≥ 0`, so `s' = s / (2 + s)`). If `v · ∇ₓ f = g₀ + ∑ⱼ ∂_{vⱼ} gⱼ` weakly on `𝕋ᵈ × ℝᵈ` with
`f, g₀, gⱼ ∈ L²_x(L²_v)` and `V = ∑ₖ ‖|η|^s 𝓕ᵥ f̂(k)‖² < ∞`, then
`∑ₖ |k|^{2s'} ‖f̂(k)‖² ≤ C (V^{1/(1+s)} (‖g₀‖²)^{s/(1+s)} + V^{2/(2+s)} (∑ⱼ ‖gⱼ‖²)^{s/(2+s)})`.

This is the square of Bouchut's (2.21) (the spatial part of (1.13)) with `κ = 1`, without the
`κ^s ‖f‖` term, which the torus does not need. The sources need no velocity weight. -/
theorem periodicSpatialEnergy_le_of_weakStationaryDivSourceTransport
    {s : ℝ} (hs : 0 ≤ s) {f g₀ : L²ₓᵥ} {g : Fin d → L²ₓᵥ}
    (hfg : IsWeakPeriodicStationaryDivSourceTransport f g₀ g)
    (hf : periodicVelocityEnergy s f ≠ ⊤) :
    periodicSpatialEnergy (s / (2 + s)) f ≤
      18432 * (periodicVelocityEnergy s f ^ (1 / (1 + s)) *
          (‖g₀‖ₑ ^ 2 : ℝ≥0∞) ^ (s / (1 + s)) +
        periodicVelocityEnergy s f ^ (2 / (2 + s)) *
          (∑ j, ‖g j‖ₑ ^ 2 : ℝ≥0∞) ^ (s / (2 + s))) := by
  have h := le_frequencyEnergy_interpolate_two_sources hs (by norm_num : (9216 : ℝ≥0∞) ≠ ⊤) hf
    (ENNReal.pow_ne_top (by simp))
    (ENNReal.sum_ne_top.mpr fun j _ => ENNReal.pow_ne_top (by simp))
    fun b hb => periodicSpatialEnergy_le_of_weakStationaryDivSourceTransport_scale hs hfg hb
  norm_num at h ⊢
  exact h

end KineticTheory.AveragingLemma

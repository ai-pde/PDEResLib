import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.UnlocalizedKineticBlocks

/-!
# The second separated interaction and the comparable interaction

The test projection for each term of He, Lemma 2.3, lies in a fixed multiple
of the ball at the main input scale.
-/

open MeasureTheory
open scoped ENNReal FourierTransform NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The Fourier-localized Schwartz projection preserves reality and has Fourier support inside the
specified radius in the sense of pointwise vanishing outside it. -/
private theorem real_schwartz_projection_support
    (m : 𝓢(Vel 3, ℂ)) (hm : ∀ ξ, m (-ξ) = star (m ξ))
    (f : 𝓢(Vel 3, ℂ)) (hf : ∀ v, (f v).im = 0) {R : ℝ}
    (hR : ∀ ξ, m ξ ≠ 0 → ‖ξ‖ < R) :
    let T := SchwartzMap.fourierMultiplierCLM ℂ (m : Vel 3 → ℂ) f
    (∀ v, (T v).im = 0) ∧ (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < R) := by
  refine ⟨PDEResLib.im_fourierMultiplierCLM_eq_zero_of_conj
    m.hasTemperateGrowth hm f hf, fun ξ hξ ↦ hR ξ ?_⟩
  intro hz
  apply hξ
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, hz, zero_smul]

/-- If `∀ v, χ (-v) = χ v`, then `(∀ i ξ, χ.low i (-ξ) = χ.low i ξ)` and `(∀ i ξ, χ.block i (-ξ) =
χ.block i ξ)`. -/
private theorem low_and_block_even (χ : Besov.Cutoff (Vel 3)) (hχ : ∀ v, χ (-v) = χ v) :
    (∀ i ξ, χ.low i (-ξ) = χ.low i ξ) ∧ (∀ i ξ, χ.block i (-ξ) = χ.block i ξ) := by
  have hlo (i : ℕ) (ξ : Vel 3) : χ.low i (-ξ) = χ.low i ξ := by
    unfold Besov.Cutoff.low
    rw [smul_neg, hχ]
  refine ⟨hlo, ?_⟩
  intro i ξ
  cases i with
  | zero => exact hlo 0 ξ
  | succ i => simp only [Besov.Cutoff.block_succ, hlo]

/-- The $L^{p}$ seminorm of `f.postcompCLM Complex.reCLM` for `volume` is bounded above by the
$L^{p}$ seminorm of `f` for `volume`. -/
private theorem eLpNorm_schwartz_re_le (f : 𝓢(Vel 3, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (f.postcompCLM Complex.reCLM) p volume ≤ eLpNorm f p volume :=
  eLpNorm_mono_ae (f.postcompCLM Complex.reCLM).continuous.aestronglyMeasurable
    (ae_of_all _ fun v ↦ Complex.abs_re_le_norm (f v))

/-- The two bounds in He, Lemma 2.3, for a fixed radial kinetic factor.
The constant includes the width of the test-frequency windows. -/
def HasLowHighAndComparableBlockBound (K : CollisionKernel 3) (φ : ℝ → ℝ)
    (s : ℝ) (B q : ℝ≥0∞) (χ : Besov.Cutoff (Vel 3)) : Prop :=
    (∀ {J j : ℕ}, J + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (f v).im = 0) →
      let G := χ.schwartzLowOp J g
      let H := χ.schwartzBlockOp j h
      let T := separatedOutputOp χ j f
      ‖signedWeakCollision K φ (fun v ↦ (G v).re) (fun v ↦ (H v).re) T‖ₑ ≤
        B *
          ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * s)) *
          (eLpNorm G q volume * eLpNorm H 2 volume * eLpNorm T 2 volume)) ∧
    (∀ (j : ℕ) (S U : Finset ℕ), (∀ l ∈ S, l < j + 5 ∧ j < l + 5) →
      (∀ m ∈ U, m ≤ j + 10 ∧ j ≤ m + 10) →
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (f v).im = 0) →
      let G := χ.schwartzBlockOp j g
      let mH : 𝓢(Vel 3, ℂ) := ∑ l ∈ S, χ.blockSchwartz l
      let mT : 𝓢(Vel 3, ℂ) := ∑ m ∈ U, χ.blockSchwartz m
      let H := SchwartzMap.fourierMultiplierCLM ℂ (mH : Vel 3 → ℂ) h
      let T := SchwartzMap.fourierMultiplierCLM ℂ (mT : Vel 3 → ℂ) f
      ‖signedWeakCollision K φ (fun v ↦ (G v).re) (fun v ↦ (H v).re) T‖ₑ ≤
        B *
          ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * s)) *
          (eLpNorm G q volume * eLpNorm H 2 volume * eLpNorm T 2 volume))

/-- Transfer a bound for band-limited tests to the two projections of (2.3)
that keep the physical kinetic factor. The comparison windows may be any
finite subwindows of the second-input and test windows. -/
theorem signedWeakCollision_le_on_low_high_and_comparable_blocks
    {K : CollisionKernel 3} {φ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    {B : ℝ≥0∞} {q : ℝ≥0∞} (χ : Besov.Cutoff (Vel 3)) (hχ : ∀ v, χ (-v) = χ v)
    (hbound : ∀ g H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
      ∀ L : ℝ, 0 < L → (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * L) →
      ‖signedWeakCollision K φ g H T‖ₑ ≤ B * ENNReal.ofReal (L ^ (2 * s)) *
        (eLpNorm g q volume * eLpNorm H 2 volume * eLpNorm T 2 volume)) :
    HasLowHighAndComparableBlockBound K φ s
      (B * ENNReal.ofReal (((2 : ℝ) ^ (10 : ℕ)) ^ (2 * s))) q χ := by
  obtain ⟨hlo, hblock⟩ := low_and_block_even χ hχ
  have hestimate (j i : ℕ) (G H T : 𝓢(Vel 3, ℂ)) (hT : ∀ v, (T v).im = 0)
      (hTs : ∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < (2 : ℝ) ^ (j + i + 1)) :
      ‖signedWeakCollision K φ (fun v ↦ (G v).re) (fun v ↦ (H v).re) T‖ₑ ≤
        (B * ENNReal.ofReal (((2 : ℝ) ^ i) ^ (2 * s))) *
          ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * s)) *
          (eLpNorm G q volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
    have hL : 0 < (2 : ℝ) ^ (j + i) := by positivity
    have hb := hbound (G.postcompCLM Complex.reCLM) (H.postcompCLM Complex.reCLM) T hT
      ((2 : ℝ) ^ (j + i)) hL (fun ξ hξ ↦ by
        simpa only [pow_succ, mul_comm] using hTs ξ hξ)
    refine hb.trans ((mul_le_mul' le_rfl
      (mul_le_mul' (mul_le_mul' (eLpNorm_schwartz_re_le G q) (eLpNorm_schwartz_re_le H 2))
        le_rfl)).trans_eq ?_)
    rw [pow_add (2 : ℝ) j i, Real.mul_rpow (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  unfold HasLowHighAndComparableBlockBound
  constructor
  · intro J j hgap g h f hf G H T
    let m : 𝓢(Vel 3, ℂ) := χ.lowSchwartz (j + 2) - χ.lowSchwartz (j - 4)
    have hm (ξ : Vel 3) : m (-ξ) = star (m ξ) := by
      simp only [m, sub_apply, Besov.Cutoff.lowSchwartz_apply, hlo,
        map_sub, Complex.star_def, Complex.conj_ofReal]
    have hms (ξ : Vel 3) (hξ : m ξ ≠ 0) : ‖ξ‖ < (2 : ℝ) ^ (j + 2 + 1) := by
      by_contra! hlarge
      apply hξ
      have hj : (2 : ℝ) ^ (j - 4 + 1) ≤ ‖ξ‖ :=
        (pow_le_pow_right₀ one_le_two (by omega)).trans hlarge
      simp only [m, sub_apply, Besov.Cutoff.lowSchwartz_apply,
        χ.low_eq_zero hlarge, χ.low_eq_zero hj, Complex.ofReal_zero, sub_zero]
    obtain ⟨hT, hTs⟩ := real_schwartz_projection_support m hm f hf hms
    refine (hestimate j 2 G H T hT hTs).trans ?_
    gcongr
    · norm_num
    · norm_num
  · intro j S U hS hU g h f hf G mH mT H T
    have hm (ξ : Vel 3) : mT (-ξ) = star (mT ξ) := by
      simp only [mT, sum_apply, Besov.Cutoff.blockSchwartz_apply, hblock,
        map_sum, Complex.star_def, Complex.conj_ofReal]
    have hms (ξ : Vel 3) (hξ : mT ξ ≠ 0) : ‖ξ‖ < (2 : ℝ) ^ (j + 10 + 1) := by
      by_contra! hlarge
      apply hξ
      simp only [mT, sum_apply]
      apply Finset.sum_eq_zero
      intro k hk
      have hj : (2 : ℝ) ^ (k + 1) ≤ ‖ξ‖ :=
        (pow_le_pow_right₀ one_le_two (by have := (hU k hk).1; omega)).trans hlarge
      rw [Besov.Cutoff.blockSchwartz_apply, χ.block_eq_zero_of_le hj, Complex.ofReal_zero]
    obtain ⟨hT, hTs⟩ := real_schwartz_projection_support mT hm f hf hms
    exact hestimate j 10 G H T hT hTs

/-- Low–high and comparable block estimates at the local square-integrability threshold. -/
theorem HasAngularTailBound.exists_low_high_and_comparable_kinetic_block_bounds_of_integrable_power
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ k : ℕ,
      ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block k z) ∧
        HasLowHighAndComparableBlockBound K φ s
          (B * ENNReal.ofReal (if k = 0 then 1 else ((2 : ℝ) ^ (k - 1)) ^ (γ + 2 * s)))
          (if k = 0 ∧ γ + 2 * s ≤ 0 then 2 else 1) χ := by
  obtain ⟨B₁, hB₁, hhigh⟩ := h.exists_enorm_signedWeakCollision_high_kinetic_block_le
    hf hs₀ hs hγ χ hχ
  let A := ENNReal.ofReal (((2 : ℝ) ^ (10 : ℕ)) ^ (2 * s))
  have heven (v : Vel 3) : χ (-v) = χ v :=
    hχ (LinearIsometryEquiv.neg ℝ : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v
  suffices hlow : ∃ B₀ : ℝ≥0∞, B₀ ≠ ⊤ ∧ ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
      ∀ g H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
      ∀ L : ℝ, 0 < L → (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * L) →
      ‖signedWeakCollision K φ g H T‖ₑ ≤ B₀ * ENNReal.ofReal (L ^ (2 * s)) *
        (eLpNorm g (if γ + 2 * s ≤ 0 then 2 else 1) volume *
          eLpNorm H 2 volume * eLpNorm T 2 volume) by
    obtain ⟨B₀, hB₀, φ₀, hφ₀, hRep, hlow⟩ := hlow
    let B := B₀ + B₁
    have hB₁B : B₁ ≤ B := le_add_self
    have hB : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hB₀, hB₁⟩
    refine ⟨B * A, ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top, fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine ⟨φ₀, hφ₀, hRep, ?_⟩
      simp only [ite_true, true_and, ENNReal.ofReal_one, mul_one]
      apply signedWeakCollision_le_on_low_high_and_comparable_blocks hs₀.le χ heven
      intro g H T hT L hL hTs
      exact (hlow g H T hT L hL hTs).trans
        (mul_le_mul' (mul_le_mul' (le_self_add : B₀ ≤ B) le_rfl) le_rfl)
    | succ k =>
      obtain ⟨φ, hφ, hRep, hkin⟩ := hhigh k
      refine ⟨φ, hφ, hRep, ?_⟩
      simp only [Nat.succ_ne_zero, ite_false, false_and, Nat.add_sub_cancel]
      rw [mul_right_comm B A]
      apply signedWeakCollision_le_on_low_high_and_comparable_blocks hs₀.le χ heven
      intro g H T hT L hL hTs
      refine (hkin g H T hT L hL hTs).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact (mul_le_mul' (mul_le_mul' hB₁B le_rfl) le_rfl).trans_eq
        (by ac_rfl)
  by_cases hneg : γ + 2 * s ≤ 0
  · simpa only [ite_eq_left hneg] using
      h.exists_enorm_signedWeakCollision_singular_low_kinetic_block_le
        hf hs₀.le hs hγ hβ χ hχ
  · simpa only [ite_eq_right hneg] using
      h.exists_enorm_signedWeakCollision_nonnegative_low_kinetic_block_le
        hf hs₀ hs (le_of_lt (lt_of_not_ge hneg)) χ hχ

/-- He, Lemma 2.3, on the separated low–high and comparable frequency projections
of (2.3), after the angular cutoff is removed. Physical index zero is He's low block.
The assembled result uses the L² estimate at the zero shifted-power endpoint. -/
theorem HasAngularTailBound.exists_low_high_and_comparable_kinetic_block_bounds
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : -1 < γ + 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ k : ℕ,
      ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block k z) ∧
        HasLowHighAndComparableBlockBound K φ s
          (B * ENNReal.ofReal (if k = 0 then 1 else ((2 : ℝ) ^ (k - 1)) ^ (γ + 2 * s)))
          (if k = 0 ∧ γ + 2 * s ≤ 0 then 2 else 1) χ := by
  exact h.exists_low_high_and_comparable_kinetic_block_bounds_of_integrable_power
    hf hs₀ hs (by linarith) (by linarith) χ hχ

end KineticTheory.Boltzmann.NonCutoff

import PDEResLib.Toolkit.HarmonicAnalysis.Pseudodifferential.Calculus.Amplitude
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Oscillatory integrals with the phase `e^{−2πi y·η}`

For an amplitude `B`, that is, a function on `E × E` which grows together with its derivatives at
most like a power of `⟨(y, η)⟩`, this file defines the oscillatory integral

`∬ e^{−2πi y·η} B(y, η) dy dη`.

It is the integral of `e^{−2πi y·η} Lᴷ B` for large `K`, where `L` is the operator `oscStep`. The
value does not depend on `K`.

## Main definitions

* `oscIntegral B`: the oscillatory integral.
* `oscCutoff n`: smooth functions with compact support that converge to `1`.

## Main results

* `IsAmplitude.oscIntegral_eq`: the formula with `Lᴷ`, for every large `K`.
* `IsAmplitude.exists_norm_oscIntegral_le`: a bound that is uniform for families of amplitudes.
* `IsAmplitude.tendsto_oscIntegral`: convergence of oscillatory integrals. Together with the
  functions `oscCutoff n` it reduces identities to absolutely convergent integrals.
-/

open MeasureTheory Filter
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

noncomputable section

namespace PDEResLib

variable {ι κ E H H' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup H'] [NormedSpace ℂ H']

/-! ### Algebraic properties of `oscStep` -/

/-- `⟨q⟩⁻² B` is smooth if `B` is. -/
private theorem contDiff_pairBracket_smul {B : E × E → H} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ fun q ↦ pairBracket q ^ (-2 : ℝ) • B q :=
  ((hasSymbolBounds_pairBracket_rpow (-2)).contDiff ()).smul hB

/-- `oscStep` preserves smoothness. -/
theorem contDiff_oscStep {B : E × E → H} (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (oscStep B) := by
  have h := contDiff_pairBracket_smul hB
  exact h.add (((h.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_snd.prodMk contDiff_fst)).const_smul (2 * π * Complex.I)⁻¹)

/-- The iterates of `oscStep` preserve smoothness. -/
theorem contDiff_oscStep_iterate {B : E × E → H} (hB : ContDiff ℝ ∞ B) (K : ℕ) :
    ContDiff ℝ ∞ (oscStep^[K] B) := by
  induction K with
  | zero => exact hB
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_oscStep ih

/-- `oscStep` commutes with continuous linear maps of the values. -/
theorem oscStep_clm_comp (L : H →L[ℂ] H') {B : E × E → H} (hB : ContDiff ℝ ∞ B) :
    (oscStep fun q ↦ L (B q)) = fun q ↦ L (oscStep B q) := by
  ext q
  have h := ((contDiff_pairBracket_smul hB).differentiable (by simp) q).hasFDerivAt
  have h1 := (L.restrictScalars ℝ).hasFDerivAt.comp q h
  have h2 : (fun q ↦ pairBracket q ^ (-2 : ℝ) • L (B q))
      = L.restrictScalars ℝ ∘ fun q ↦ pairBracket q ^ (-2 : ℝ) • B q := by
    ext q
    exact ((L.restrictScalars ℝ).map_smul _ _).symm
  simp only [oscStep, h2, h1.fderiv, map_add, map_smul]
  simp

/-- `oscStep` is additive on smooth functions. -/
theorem oscStep_add {B B' : E × E → H} (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B') :
    (oscStep fun q ↦ B q + B' q) = fun q ↦ oscStep B q + oscStep B' q := by
  ext q
  have h := (contDiff_pairBracket_smul hB).differentiable (by simp) q
  have h' := (contDiff_pairBracket_smul hB').differentiable (by simp) q
  simp only [oscStep, smul_add]
  rw [fderiv_fun_add h h', add_apply, smul_add]
  abel

/-- The iterates of `oscStep` commute with continuous linear maps of the values. -/
theorem oscStep_iterate_clm_comp (L : H →L[ℂ] H') {B : E × E → H} (hB : ContDiff ℝ ∞ B) (K : ℕ) :
    oscStep^[K] (fun q ↦ L (B q)) = fun q ↦ L (oscStep^[K] B q) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Function.iterate_succ_apply', ih, oscStep_clm_comp L (contDiff_oscStep_iterate hB K)]
    simp only [Function.iterate_succ_apply']

/-- The iterates of `oscStep` are additive on smooth functions. -/
theorem oscStep_iterate_add {B B' : E × E → H} (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B')
    (K : ℕ) : oscStep^[K] (fun q ↦ B q + B' q)
      = fun q ↦ oscStep^[K] B q + oscStep^[K] B' q := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Function.iterate_succ_apply', ih, oscStep_add (contDiff_oscStep_iterate hB K)
      (contDiff_oscStep_iterate hB' K)]
    simp only [Function.iterate_succ_apply']

/-- `oscStep` is local: it depends only on the function near the point. -/
theorem _root_.Filter.EventuallyEq.oscStep_iterate {B B' : E × E → H} {q : E × E}
    (h : B =ᶠ[𝓝 q] B') (K : ℕ) : oscStep^[K] B =ᶠ[𝓝 q] oscStep^[K] B' := by
  induction K with
  | zero => exact h
  | succ K ih =>
    simp only [Function.iterate_succ_apply']
    filter_upwards [ih.eventuallyEq_nhds] with r hr
    have h1 : (fun q ↦ pairBracket q ^ (-2 : ℝ) • oscStep^[K] B q)
        =ᶠ[𝓝 r] fun q ↦ pairBracket q ^ (-2 : ℝ) • oscStep^[K] B' q := by
      filter_upwards [hr] with s hs
      rw [hs]
    simp only [oscStep, h1.fderiv_eq, hr.eq_of_nhds]

/-! ### The oscillatory integral -/

/-- The oscillatory integral `∬ e^{−2πi y·η} B(y, η) dy dη`. It is the common value, for all large
`K`, of the integrals of `e^{−2πi y·η} Lᴷ B`, where `L` is `oscStep`. -/
def oscIntegral [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (B : E × E → H) : H :=
  limUnder atTop fun K : ℕ ↦ ∫ q, oscPhase q • oscStep^[K] B q

namespace IsAmplitude

variable {M : ℝ} {B : ι → E × E → H}

/-- The iterates of `oscStep` lower the growth of an amplitude. -/
theorem oscStep_iterate (hB : IsAmplitude M B) (K : ℕ) :
    IsAmplitude (M - K) fun i ↦ oscStep^[K] (B i) := by
  induction K with
  | zero => simpa using hB
  | succ K ih =>
    simp only [Function.iterate_succ_apply']
    have h := ih.oscStep
    push_cast
    rwa [← sub_sub]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The oscillatory integral as an absolutely convergent integral.** -/
theorem oscIntegral_eq (hB : IsAmplitude M B) {K : ℕ} (hK : M - K < -Module.finrank ℝ (E × E))
    (i : ι) : oscIntegral (B i) = ∫ q, oscPhase q • oscStep^[K] (B i) q := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop K] with N hN
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    simp only [Function.iterate_succ_apply']
    refine ih.trans ((hB.oscStep_iterate N).integral_oscStep ?_ i).symm
    have : (K : ℝ) ≤ N := by exact_mod_cast hN
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- There are exponents `K` as in `oscIntegral_eq`. -/
theorem _root_.PDEResLib.exists_sub_lt_neg_finrank (M : ℝ) :
    ∃ K : ℕ, M - K < -Module.finrank ℝ (E × E) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (M + Module.finrank ℝ (E × E))
  exact ⟨K, by linarith⟩

/-- For amplitudes that decay fast enough, the oscillatory integral is the usual integral. -/
theorem oscIntegral_eq_integral (hB : IsAmplitude M B) (hM : M < -Module.finrank ℝ (E × E))
    (i : ι) : oscIntegral (B i) = ∫ q, oscPhase q • B i q := by
  simpa using hB.oscIntegral_eq (K := 0) (by simpa using hM) i

/-- **Uniform bound.** The oscillatory integrals of a family of amplitudes are bounded. -/
theorem exists_norm_oscIntegral_le (hB : IsAmplitude M B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖oscIntegral (B i)‖ ≤ C := by
  obtain ⟨K, hK⟩ := exists_sub_lt_neg_finrank (E := E) M
  obtain ⟨C, hC⟩ := (hB.oscStep_iterate K).norm_le
  refine ⟨max (∫ q : E × E, C * pairBracket q ^ (M - K)) 0, le_max_right _ _, fun i ↦ ?_⟩
  rw [hB.oscIntegral_eq hK]
  refine le_trans (norm_integral_le_of_norm_le ((integrable_pairBracket_rpow hK).const_mul C)
    (.of_forall fun q ↦ ?_)) (le_max_left _ _)
  rw [norm_smul, norm_oscPhase, one_mul]
  exact hC i q

/-- The oscillatory integral commutes with continuous linear maps of the values. -/
theorem oscIntegral_clm_comp [CompleteSpace H] [CompleteSpace H'] (hB : IsAmplitude M B)
    (L : H →L[ℂ] H') (i : ι) : (oscIntegral fun q ↦ L (B i q)) = L (oscIntegral (B i)) := by
  obtain ⟨K, hK⟩ := exists_sub_lt_neg_finrank (E := E) M
  have hL : IsAmplitude M fun i q ↦ L (B i q) :=
    HasSymbolBounds.clm_comp (L.restrictScalars ℝ) hB fun q ↦ pairBracket_rpow_nonneg _ _
  rw [hB.oscIntegral_eq hK, hL.oscIntegral_eq hK, oscStep_iterate_clm_comp L (hB.contDiff i),
    ← L.integral_comp_comm ((hB.oscStep_iterate K).integrable_oscPhase_smul hK i)]
  simp

/-- The oscillatory integral commutes with multiplication by constants. -/
theorem oscIntegral_smul [CompleteSpace H] (hB : IsAmplitude M B) (c : ℂ) (i : ι) :
    (oscIntegral fun q ↦ c • B i q) = c • oscIntegral (B i) :=
  hB.oscIntegral_clm_comp (c • ContinuousLinearMap.id ℂ H) i

/-- The oscillatory integral is additive. -/
theorem oscIntegral_add {B' : ι → E × E → H} (hB : IsAmplitude M B) (hB' : IsAmplitude M B')
    (i : ι) : (oscIntegral fun q ↦ B i q + B' i q) = oscIntegral (B i) + oscIntegral (B' i) := by
  obtain ⟨K, hK⟩ := exists_sub_lt_neg_finrank (E := E) M
  have h : IsAmplitude M fun i q ↦ B i q + B' i q := HasSymbolBounds.add hB hB'
  rw [hB.oscIntegral_eq hK, hB'.oscIntegral_eq hK, h.oscIntegral_eq hK,
    oscStep_iterate_add (hB.contDiff i) (hB'.contDiff i),
    ← integral_add ((hB.oscStep_iterate K).integrable_oscPhase_smul hK i)
      ((hB'.oscStep_iterate K).integrable_oscPhase_smul hK i)]
  simp only [smul_add]

/-- The oscillatory integral commutes with finite sums. -/
theorem oscIntegral_sum {s : Finset κ} {B : κ → ι → E × E → H}
    (hB : ∀ k ∈ s, IsAmplitude M (B k)) (i : ι) :
    (oscIntegral fun q ↦ ∑ k ∈ s, B k i q) = ∑ k ∈ s, oscIntegral (B k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := (HasSymbolBounds.zero (ι := ι) (F := H) (w := fun q : E × E ↦ pairBracket q ^ M)
      (p := fun _ ↦ normSeminorm ℝ (E × E)))
    have h1 := IsAmplitude.oscIntegral_add h h i
    simpa using h1
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [IsAmplitude.oscIntegral_add (hB k (by simp))
      (HasSymbolBounds.sum fun j hj ↦ hB j (by simp [hj])) i, ih fun j hj ↦ hB j (by simp [hj])]

/-- **Convergence of oscillatory integrals.** If the amplitudes `B n` have uniform bounds, and if
near every point they are eventually equal to the amplitude `A`, then their oscillatory integrals
converge to that of `A`. -/
theorem tendsto_oscIntegral {l : Filter ι} [l.IsCountablyGenerated] (hB : IsAmplitude M B)
    {A : E × E → H} (hA : IsAmplitude M fun _ : Unit ↦ A) (h : ∀ q, ∀ᶠ n in l, B n =ᶠ[𝓝 q] A) :
    Tendsto (fun n ↦ oscIntegral (B n)) l (𝓝 (oscIntegral A)) := by
  obtain ⟨K, hK⟩ := exists_sub_lt_neg_finrank (E := E) M
  obtain ⟨C, hC⟩ := (hB.oscStep_iterate K).norm_le
  rw [hA.oscIntegral_eq hK ()]
  simp only [hB.oscIntegral_eq hK]
  refine tendsto_integral_filter_of_dominated_convergence (fun q ↦ C * pairBracket q ^ (M - K))
    (.of_forall fun n ↦ ((hB.oscStep_iterate K).integrable_oscPhase_smul hK n).1)
    (.of_forall fun n ↦ .of_forall fun q ↦ ?_) ((integrable_pairBracket_rpow hK).const_mul C)
    (.of_forall fun q ↦ ?_)
  · rw [norm_smul, norm_oscPhase, one_mul]
    exact hC n q
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h q] with n hn
    rw [(hn.oscStep_iterate K).eq_of_nhds]

end IsAmplitude

/-! ### Cutoffs -/

section Cutoff

variable [FiniteDimensional ℝ E]

/-- The function `ψ(q / (n + 1))`, where `ψ` is smooth with compact support and equal to `1` on the
unit ball. -/
def oscCutoff (n : ℕ) (q : E × E) : ℝ :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : E × E)) (((n : ℝ) + 1)⁻¹ • q)

/-- The cutoffs are smooth. -/
theorem contDiff_oscCutoff (n : ℕ) : ContDiff ℝ ∞ (oscCutoff n : E × E → ℝ) :=
  (ContDiffBump.contDiff _).comp (contDiff_id.const_smul _)

/-- The cutoffs have compact support. -/
theorem hasCompactSupport_oscCutoff (n : ℕ) : HasCompactSupport (oscCutoff n : E × E → ℝ) :=
  (ContDiffBump.hasCompactSupport _).comp_smul (by positivity)

/-- The absolute values of the cutoffs are at most `1`. -/
theorem norm_oscCutoff_le (n : ℕ) (q : E × E) : ‖oscCutoff n q‖ ≤ 1 := by
  rw [oscCutoff, Real.norm_of_nonneg (ContDiffBump.nonneg _)]
  exact ContDiffBump.le_one _

/-- Near every point the cutoffs are eventually equal to `1`. -/
theorem eventually_oscCutoff_eq_one (q : E × E) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ r in 𝓝 q, oscCutoff n r = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖q‖ + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  filter_upwards [Metric.ball_mem_nhds q zero_lt_one] with r hr
  refine ContDiffBump.one_of_mem_closedBall _ ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_one]
  have h1 : ‖r‖ ≤ ‖q‖ + 1 := by
    have h2 := norm_sub_norm_le r q
    rw [← dist_eq_norm] at h2
    linarith [Metric.mem_ball.1 hr]
  have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Near every point the products of `B` with the cutoffs are eventually equal to `B`. -/
theorem eventually_oscCutoff_smul_eventuallyEq (B : E × E → H) (q : E × E) :
    ∀ᶠ n : ℕ in atTop, (fun r ↦ oscCutoff n r • B r) =ᶠ[𝓝 q] B := by
  filter_upwards [eventually_oscCutoff_eq_one q] with n hn
  filter_upwards [hn] with r hr
  rw [hr, one_smul]

/-- The derivatives of the cutoffs are bounded uniformly in `n`. -/
theorem hasSymbolBounds_oscCutoff : HasSymbolBounds (fun q : E × E ↦ pairBracket q ^ (0 : ℝ))
    (fun _ ↦ normSeminorm ℝ (E × E)) (oscCutoff : ℕ → E × E → ℝ) := by
  let ψ : ContDiffBump (0 : E × E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have h1 : HasSymbolBounds (fun q : E × E ↦ pairBracket q ^ (0 : ℝ))
      (fun _ ↦ normSeminorm ℝ (E × E)) fun (_ : ℕ) ↦ (ψ : E × E → ℝ) := by
    refine ⟨fun _ ↦ ψ.contDiff, fun n ↦ ?_⟩
    obtain ⟨C, hC⟩ := (ψ.contDiff.continuous_iteratedFDeriv (m := n)
      (n := ∞) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (ψ.hasCompactSupport.iteratedFDeriv n)
    refine ⟨C, fun _ q v ↦ ((iteratedFDeriv ℝ n ψ q).le_opNorm v).trans ?_⟩
    simp only [Real.rpow_zero, mul_one, coe_normSeminorm]
    gcongr
    exact hC q
  refine h1.comp_clm (fun q ↦ pairBracket_rpow_nonneg _ _)
    (fun n ↦ ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (E × E)) (A := 1) (by simp) zero_le_one
    fun n _ v ↦ ?_
  simp only [coe_normSeminorm, smul_apply, ContinuousLinearMap.id_apply, norm_smul, norm_inv]
  rw [one_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ (by simp))

/-- The products of the cutoffs with a family of amplitudes are amplitudes, uniformly. -/
theorem IsAmplitude.oscCutoff_smul {M : ℝ} {B : ι → E × E → H} (hB : IsAmplitude M B) :
    IsAmplitude M fun (k : ℕ × ι) q ↦ oscCutoff k.1 q • B k.2 q := by
  have h := IsAmplitude.bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    (hasSymbolBounds_oscCutoff.reindex fun k : ℕ × ι ↦ k.1) (HasSymbolBounds.reindex hB Prod.snd)
  simpa using h

/-- The product of a family of amplitudes with a cutoff is an amplitude of every growth. -/
theorem IsAmplitude.oscCutoff_smul_of_growth {M : ℝ} {B : ι → E × E → H} (hB : IsAmplitude M B)
    (n : ℕ) (M' : ℝ) : IsAmplitude M' fun i q ↦ oscCutoff n q • B i q := by
  have h1 := IsAmplitude.bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    (hasSymbolBounds_of_hasCompactSupport (ι := ι) (contDiff_oscCutoff (E := E) n)
      (hasCompactSupport_oscCutoff n) (continuous_pairBracket_rpow (M' - M))
      fun q ↦ Real.rpow_pos_of_pos (pairBracket_pos q) _) hB
  simpa only [sub_add_cancel, ContinuousLinearMap.lsmul_apply] using h1

/-- The oscillatory integral is the limit of absolutely convergent integrals with cutoffs. -/
theorem IsAmplitude.tendsto_oscIntegral_oscCutoff [MeasurableSpace E] [BorelSpace E] {M : ℝ}
    {B : ι → E × E → H} (hB : IsAmplitude M B) (i : ι) :
    Tendsto (fun n : ℕ ↦ oscIntegral fun q ↦ oscCutoff n q • B i q) atTop
      (𝓝 (oscIntegral (B i))) := by
  exact IsAmplitude.tendsto_oscIntegral
    (HasSymbolBounds.reindex hB.oscCutoff_smul fun n : ℕ ↦ (n, i))
    (HasSymbolBounds.reindex hB fun _ ↦ i) (eventually_oscCutoff_smul_eventuallyEq (B i))

end Cutoff

end PDEResLib
